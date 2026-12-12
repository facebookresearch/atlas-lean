/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coexistence equilibrium of the ratio-dependent predator-prey model

The prey and predator rates define equilibria and interior equilibria. For positive parameters
`a, b, c, m, f, d`, `coexistence_iff` proves the predator-free equilibrium `(a / b, 0)`,
characterizes interior-equilibrium existence by `d < f` and `0 < a m f - c f + c d`, and
identifies the unique interior point. The proof clears the positive population denominator
and uses the resulting polynomial identities; the converse verifies a positive witness.

Sources: S.-B. Hsu, T.-W. Hwang and Y. Kuang, "Global analysis of the Michaelis-Menten-type
ratio-dependent predator-prey system", J. Math. Biol. 42 (2001), 489-506,
doi:10.1007/s002850100079, §2.1, p. 493, and p. 503 (the existence condition, with carrying
capacity `K = a / b`); M. W. Yasin, N. Ahmed, M. S. Iqbal, A. Raza, M. Rafiq, E. M. T. Eldin and
I. Khan, "Spatio-temporal numerical modeling of stochastic predator-prey model",
Sci. Rep. 13 (2023), doi:10.1038/s41598-023-28324-6, Results and discussion section,
equilibria of Eqs. (2)-(3) (the explicit interior point).
-/

@[expose] public section

namespace WantedExt.Biology.RatioDependentPredatorPreyWanted

/-- **Prey rate.** The prey component `P (a - b P) - c P Q / (m Q + P)` of the
ratio-dependent vector field at `(P, Q)`. -/
noncomputable def preyRate (a b c m P Q : ℝ) : ℝ :=
  P * (a - b * P) - c * P * Q / (m * Q + P)

/-- **Predator rate.** The predator component `-d Q + f P Q / (m Q + P)` of the
ratio-dependent vector field at `(P, Q)`. -/
noncomputable def predatorRate (d f m P Q : ℝ) : ℝ :=
  -d * Q + f * P * Q / (m * Q + P)

/-- **Equilibrium.** `(P, Q)` is an equilibrium of the ratio-dependent model with parameters
`a, b, c, m, f, d`: both rates vanish there. With a quotient by `0` taken to be `0`, `(0, 0)` is
an equilibrium. -/
def IsEquilibrium (a b c m f d P Q : ℝ) : Prop :=
  preyRate a b c m P Q = 0 ∧ predatorRate d f m P Q = 0

/-- **Interior equilibrium.** `(P, Q)` is an interior (coexistence) equilibrium: both densities
are positive and `(P, Q)` is an equilibrium. -/
def IsInteriorEquilibrium (a b c m f d P Q : ℝ) : Prop :=
  0 < P ∧ 0 < Q ∧ IsEquilibrium a b c m f d P Q

private theorem interior_relations (a b c m f d P Q : ℝ) (hm : 0 < m)
    (h : IsInteriorEquilibrium a b c m f d P Q) :
    d * m * Q = (f - d) * P ∧ b * m * f * P = a * m * f - c * f + c * d := by
  obtain ⟨hP, hQ, hprey, hpred⟩ := h
  have hS : 0 < m * Q + P := add_pos (mul_pos hm hQ) hP
  change P * (a - b * P) - c * P * Q / (m * Q + P) = 0 at hprey
  change -d * Q + f * P * Q / (m * Q + P) = 0 at hpred
  have hprey' := (div_eq_iff hS.ne').mp (sub_eq_zero.mp hprey).symm
  have hpred' := (div_eq_iff hS.ne').mp (by linarith :
    f * P * Q / (m * Q + P) = d * Q)
  have hA : (a - b * P) * (m * Q + P) = c * Q := by
    apply mul_left_cancel₀ hP.ne'
    nlinarith only [hprey']
  have hD : d * (m * Q + P) = f * P := by
    apply mul_right_cancel₀ hQ.ne'
    nlinarith only [hpred']
  have hQrel : d * m * Q = (f - d) * P := by nlinarith only [hD]
  have hAD : (a - b * P) * f * P = c * d * Q := calc
    _ = (a - b * P) * (d * (m * Q + P)) := by rw [hD]; ring
    _ = d * ((a - b * P) * (m * Q + P)) := by ring
    _ = c * d * Q := by rw [hA]; ring
  have hcancel : m * (a - b * P) * f = c * (f - d) := by
    apply mul_right_cancel₀ hP.ne'
    calc
      _ = m * ((a - b * P) * f * P) := by ring
      _ = c * (d * m * Q) := by rw [hAD]; ring
      _ = c * ((f - d) * P) := by rw [hQrel]
      _ = _ := by ring
  exact ⟨hQrel, by nlinarith only [hcancel]⟩

private theorem equilibrium_of_relations (a b c m f d P Q : ℝ) (hm : 0 < m)
    (hd : 0 < d) (hP : 0 < P) (hQ : 0 < Q)
    (hQrel : d * m * Q = (f - d) * P)
    (hPrel : b * m * f * P = a * m * f - c * f + c * d) :
    IsEquilibrium a b c m f d P Q := by
  have hS : 0 < m * Q + P := add_pos (mul_pos hm hQ) hP
  have hD : d * (m * Q + P) = f * P := by nlinarith only [hQrel]
  have hcancel : m * (a - b * P) * f = c * (f - d) := by
    nlinarith only [hPrel]
  have hAD : (a - b * P) * f * P = c * d * Q := by
    apply mul_left_cancel₀ hm.ne'
    nlinarith only [congrArg (fun x => x * P) hcancel, congrArg (fun x => c * x) hQrel]
  have hA : (a - b * P) * (m * Q + P) = c * Q := by
    apply mul_left_cancel₀ hd.ne'
    nlinarith only [congrArg (fun x => (a - b * P) * x) hD, hAD]
  have hprey : c * P * Q / (m * Q + P) = P * (a - b * P) := by
    apply (div_eq_iff hS.ne').mpr
    nlinarith only [congrArg (fun x => P * x) hA]
  have hpred : f * P * Q / (m * Q + P) = d * Q := by
    apply (div_eq_iff hS.ne').mpr
    nlinarith only [congrArg (fun x => x * Q) hD]
  constructor
  · change P * (a - b * P) - c * P * Q / (m * Q + P) = 0
    rw [hprey, sub_self]
  · change -d * Q + f * P * Q / (m * Q + P) = 0
    rw [hpred]
    ring

/-- **Coexistence equilibrium of the ratio-dependent predator-prey model.** Let `a, b, c, m, f,
d > 0`. Then `(a / b, 0)` is an equilibrium; an interior equilibrium exists if and only if
`f > d` and `a m f - c f + c d > 0`; and every interior equilibrium is the explicit point
`P = ((a m - c) f + c d) / (b m f)`,
`Q = (f - d) (a m f - c f + c d) / (b d m ^ 2 f)`. The predator-free point is stated as
`(a / b, 0)` (the source prints `(1, 0)`, an equilibrium only when `a = b`).

Sources: Hsu, Hwang and Kuang (2001), doi:10.1007/s002850100079, §2.1, p. 493, and p. 503
(the existence condition, with carrying capacity `K = a / b`); Yasin et al. (2023),
doi:10.1038/s41598-023-28324-6, Results and discussion section, equilibria of Eqs. (2)-(3)
(the explicit interior point). -/
public theorem coexistence_iff (a b c m f d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 0 < m) (hf : 0 < f) (hd : 0 < d) :
    IsEquilibrium a b c m f d (a / b) 0 ∧
      ((∃ P Q, IsInteriorEquilibrium a b c m f d P Q) ↔
        (d < f ∧ 0 < a * m * f - c * f + c * d)) ∧
      ∀ P Q, IsInteriorEquilibrium a b c m f d P Q →
        P = ((a * m - c) * f + c * d) / (b * m * f) ∧
          Q = (f - d) * (a * m * f - c * f + c * d) / (b * d * m ^ 2 * f)
    := by
  have hbmf : 0 < b * m * f := mul_pos (mul_pos hb hm) hf
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · constructor
    · apply mul_left_cancel₀ (mul_pos hc (div_pos ha hb)).ne'
      simp [preyRate, hb.ne', mul_div_cancel₀]
    · simp [predatorRate]
  · constructor
    · rintro ⟨P, Q, h⟩
      obtain ⟨hQrel, hPrel⟩ := interior_relations a b c m f d P Q hm h
      have hdmQ : 0 < d * m * Q := mul_pos (mul_pos hd hm) h.2.1
      have hfd : 0 < f - d := (mul_pos_iff_of_pos_right h.1).mp (hQrel ▸ hdmQ)
      refine ⟨sub_pos.mp hfd, ?_⟩
      rw [← hPrel]
      exact mul_pos hbmf h.1
    · rintro ⟨hdf, hN⟩
      let P := (a * m * f - c * f + c * d) / (b * m * f)
      let Q := (f - d) * P / (d * m)
      have hP : 0 < P := div_pos hN hbmf
      have hQ : 0 < Q := div_pos (mul_pos (sub_pos.mpr hdf) hP) (mul_pos hd hm)
      have hPrel : b * m * f * P = a * m * f - c * f + c * d := by
        dsimp [P]
        rw [mul_div_cancel₀ _ hbmf.ne']
      have hQrel : d * m * Q = (f - d) * P := by
        dsimp [Q]
        rw [mul_div_cancel₀ _ (mul_pos hd hm).ne']
      exact ⟨P, Q, hP, hQ,
        equilibrium_of_relations a b c m f d P Q hm hd hP hQ hQrel hPrel⟩
  · intro P Q h
    obtain ⟨hQrel, hPrel⟩ := interior_relations a b c m f d P Q hm h
    constructor
    · apply (eq_div_iff hbmf.ne').mpr
      nlinarith only [hPrel]
    · apply (eq_div_iff (by positivity : b * d * m ^ 2 * f ≠ 0)).mpr
      nlinarith only [congrArg (fun x => x * (b * m * f)) hQrel,
        congrArg (fun x => (f - d) * x) hPrel]

end WantedExt.Biology.RatioDependentPredatorPreyWanted
