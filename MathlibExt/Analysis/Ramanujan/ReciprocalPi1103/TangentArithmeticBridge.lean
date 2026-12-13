/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.TangentJets
public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Russell29K

/-! # The real tangent derivation of the explicit Russell polynomial

On a regular arc of `P=0`, the derivative of *every* polynomial is its tangent-field derivative
times the same speed. This holds for all three iterates needed by the Schwarzian polynomial. -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Guillera1103.Russell29 Set Filter Real Legendre14 PolyCert
open Guillera1103.Russell29K (Dop)
open scoped Topology
noncomputable section

abbrev BiFun := ℝ → ℝ → ℝ

def IsListPoly (f : BiFun) : Prop := ∃ l : List (ℤ × ℕ × ℕ), f = fun u v => evalM l u v

private theorem listPoly_path_deriv {f : BiFun} (hf : IsListPoly f) {U V : ℝ → ℝ} {x u' v' : ℝ}
    (hu : HasDerivAt U u' x) (hv : HasDerivAt V v' x)
    (hP : ∀ᶠ t in 𝓝 x, P (U t) (V t) = 0) (hn : evalM (dU monos) (U x) (V x) ≠ 0) :
    HasDerivAt (fun t => f (U t) (V t))
      ((-v' / evalM (dU monos) (U x) (V x)) * Dop f (U x) (V x)) x := by
  obtain ⟨l,rfl⟩ := hf
  have fst (m : List (ℤ × ℕ × ℕ)) (u v : ℝ) : deriv (fun a : ℝ => evalM m a v) u
      = evalM (dU m) u v := by
    have h := hasDerivAt_evalM m (hasDerivAt_const u v)
    simpa only [mul_zero,add_zero] using h.deriv
  have hd : Dop (fun u v : ℝ => evalM l u v) (U x) (V x) =
      evalM (dV monos) (U x) (V x) * evalM (dU l) (U x) (V x) -
      evalM (dU monos) (U x) (V x) * evalM (dV l) (U x) (V x) := by
    unfold Dop P
    rw [(hasDerivAt_evalM_snd monos _ _).deriv,(hasDerivAt_evalM_snd l _ _).deriv,fst,fst]
  rw [hd]; exact tangent_eq hu hv hP hn l

/- Converts a tangent-field identity on `P=0` to an identity of ordinary derivatives on a regular
arc of that curve. The auxiliary functions are supplied with polynomial representations, to avoid
expanding their monomial lists in the chain rule. -/
theorem K_along_regular_arc {s u : BiFun} (hs : IsListPoly s) (hu : IsListPoly u)
    (hu1 : IsListPoly (Dop u))
    (hs2 : IsListPoly (Dop (Dop s))) (hu2 : IsListPoly (Dop (Dop u)))
    (hK : ∀ p q : ℝ, P p q = 0 → RussellK (s p q) (u p q) (Dop s p q)
      (Dop (Dop s) p q) (Dop (Dop (Dop s)) p q)
      (Dop u p q) (Dop (Dop u) p q) (Dop (Dop (Dop u)) p q) = 0)
    {U V : ℝ → ℝ} {x : ℝ} (ha : AnalyticAt ℝ U x) (hb : AnalyticAt ℝ V x)
    (hP : ∀ᶠ t in 𝓝 x, P (U t) (V t) = 0) (hn : evalM (dU monos) (U x) (V x) ≠ 0) :
    let S := fun t => s (U t) (V t)
    let T := fun t => u (U t) (V t)
    RussellK (S x) (T x) (deriv S x) (deriv (deriv S) x) (deriv (deriv (deriv S)) x)
      (deriv T x) (deriv (deriv T) x) (deriv (deriv (deriv T)) x) = 0 := by
  intro S T
  let den := fun t => evalM (dU monos) (U t) (V t)
  have hE (l : List (ℤ × ℕ × ℕ)) : AnalyticAt ℝ (fun t => evalM l (U t) (V t)) x := by
    induction l with
    | nil => simpa [evalM] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (0:ℝ)) x)
    | cons c cs ih =>
      change AnalyticAt ℝ (fun t => (c.1:ℝ) * U t^c.2.1 * V t^c.2.2 + evalM cs (U t) (V t)) x
      exact (((analyticAt_const.mul (ha.pow _)).mul (hb.pow _)).add ih)
  have hden : AnalyticAt ℝ den x := hE _
  let c := fun t => -deriv V t/den t
  have hc : AnalyticAt ℝ c x := hb.deriv.neg.div hden hn
  have he := hden.continuousAt.eventually_ne hn
  have H (f : BiFun) (hf : IsListPoly f) :
      ∀ᶠ t in 𝓝 x, HasDerivAt (fun r => f (U r) (V r)) (c t*Dop f (U t) (V t)) t := by
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,eventually_eventually_nhds.mpr
        hP,he] with t h₁ h₂ hp hne
    exact listPoly_path_deriv hf h₁.differentiableAt.hasDerivAt
        h₂.differentiableAt.hasDerivAt hp hne
  have hs1 : IsListPoly (Dop s) := by
    obtain ⟨l, rfl⟩ := hs
    exact ⟨Guillera1103.Russell29K.Dl l, Guillera1103.Russell29K.Dop_evalM l⟩
  exact K_of_tangent_jets hc (H _ hs) (H _ hs1) (H _ hs2) (H _ hu) (H _ hu1) (H _ hu2)
    (hK (U x) (V x) hP.self_of_nhds)

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
