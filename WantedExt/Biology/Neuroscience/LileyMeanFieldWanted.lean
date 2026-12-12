/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.LileyMeanField

/-!
# Well-posedness and absorbing sets of the Liley mean field EEG model

Statements about the model of `Domains.Biology.Neuroscience.LileyMeanField` on the periodic domain
`Ω = (0, per)²`:

* `exists_unique_weakSolution`, `weakSolution_continuousDependence`,
  `weakSolution_semigroup`, `weakSolution_state_continuous`: existence, uniqueness and continuous
  dependence on the data of the weak solutions, which form a continuous semigroup for a
  time-independent input;
* `exists_unique_strongSolution`: the strong solutions;
* `solution_stays_in_cones`, `bioRegion_subset_weakPhaseSet`, `bioRegion_subset_strongPhaseSet`,
  `weakPhaseSet_nonempty`, `weakPhaseSet_isSeqClosed`, `weakPhaseSet_positivelyInvariant` and their
  strong versions: the biophysical invariance and the phase sets `D_w` and `D_s`;
* `exists_absorbingSet_weak`, `exists_absorbingSet_strong`: bounded absorbing sets under the
  hypotheses `Params.AbsorbingHyp`, which the ranges of Table 1 satisfy
  (`Params.absorbingHyp_of_ranges`);
* `exists_noncompact_equilibria`: parameters and an input for which the set of equilibria is
  noncompact and there is no compact global attractor.

The page reads the input of the absorbing-set theorem as `g ∈ L^∞(0, ∞; D_g)`; since the semigroup
needs a time-independent input, the statements take `g` independent of time, bounded and in the cone
`D_g`.

## References

* F. Shirani, W. M. Haddad, R. de la Llave, *On the global dynamics of an electroencephalographic
  mean field model of the neocortex*, SIAM J. Appl. Dyn. Syst. 16 (2017), 1969–2029,
  <https://doi.org/10.1137/16m1098577>; numbering of arXiv:1610.03140v2.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.LileyMeanFieldWanted

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open Domains.Biology.Neuroscience.LileyMeanField

/-- **Existence and uniqueness of weak solutions.** For parameters in their ranges, `T > 0`, an
input `g ∈ L²(0, T; L²(Ω))` and weak initial data `v₀, i₀, i₀', w₀', w₀` (`L²`, `L²`, `L²`, `L²`,
`H¹_per`), there is an `Ω`-periodic weak solution of the initial value problem on `[0, T]`, and any
two weak solutions agree almost everywhere on `(0, T) × Ω`.

Source: Shirani–Haddad–de la Llave (2017), Theorem 4.5. -/
public theorem_wanted exists_unique_weakSolution (p : Params) (hp : p.IsValid) (T : ℝ) (hT : 0 < T)
    (g : Pop → Pop → ℝ → E 2 → ℝ) (hg : ∀ Y X, MemLqSobolev 2 0 2 T (cell p.per) (g Y X))
    (u₀ : State) (hu : u₀.IsWeakData p.per) :
    ∃ s : Solution, IsWeakSolution p T g u₀ s ∧
      ∀ s' : Solution, IsWeakSolution p T g u₀ s' → s.AEEq p.per T s'

/-- **Continuous dependence on the data.** For parameters in their ranges, `T > 0`, an input
`g ∈ L²(0, T; L²(Ω))` and weak initial data `u₀`, for every `ε > 0` there is `δ > 0` such that for
weak initial data `u₁` at distance less than `δ` from `u₀`, the states at every time `t ∈ [0, T]` of
any weak solutions from `u₀` and from `u₁` are at distance less than `ε`.

Source: Shirani–Haddad–de la Llave (2017), Section 4 and Proposition 5.1 (the weak solution
operators are continuous on the phase space). -/
public theorem_wanted weakSolution_continuousDependence (p : Params) (hp : p.IsValid) (T : ℝ)
    (hT : 0 < T) (g : Pop → Pop → ℝ → E 2 → ℝ)
    (hg : ∀ Y X, MemLqSobolev 2 0 2 T (cell p.per) (g Y X)) (u₀ : State)
    (hu : u₀.IsWeakData p.per) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ u₁ : State, u₁.IsWeakData p.per → State.edist p.per u₀ u₁ < δ →
      ∀ s₀ s₁ : Solution, IsWeakSolution p T g u₀ s₀ → IsWeakSolution p T g u₁ s₁ →
        ∀ t ∈ Icc (0 : ℝ) T, State.edist p.per (s₀.state t) (s₁.state t) < ε

/-- **The weak solution operators form a semigroup.** For parameters in their ranges, a
time-independent input `g ∈ L²(Ω)` and a weak solution `s` from weak initial data `u₀` on `[0, T]`,
the state `s(t₀)` is weak data at every `t₀ ∈ [0, T)` and the solution `s` shifted by `t₀` is a weak
solution on `[0, T - t₀]` from `s(t₀)`.

Source: Shirani–Haddad–de la Llave (2017), Section 4 and Proposition 5.1. -/
public theorem_wanted weakSolution_semigroup (p : Params) (hp : p.IsValid) (T : ℝ) (hT : 0 < T)
    (g : Pop → Pop → E 2 → ℝ) (hg : ∀ Y X, MemL2 p.per (g Y X)) (u₀ : State)
    (hu : u₀.IsWeakData p.per) (s : Solution) (hs : IsWeakSolution p T (constInput g) u₀ s)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico (0 : ℝ) T) :
    (s.state t₀).IsWeakData p.per ∧
      IsWeakSolution p (T - t₀) (constInput g) (s.state t₀) (s.shift t₀)

/-- **The weak solutions are continuous in the phase space.** For parameters in their ranges, a
time-independent input `g ∈ L²(Ω)` and a weak solution `s` on `[0, T]`, the state `s(t)` is
continuous in `t ∈ [0, T]` for the distance of `L² × L² × L² × H¹_per × L²`.

Source: Shirani–Haddad–de la Llave (2017), Section 4 and Proposition 5.1. -/
public theorem_wanted weakSolution_state_continuous (p : Params) (hp : p.IsValid) (T : ℝ)
    (hT : 0 < T) (g : Pop → Pop → E 2 → ℝ) (hg : ∀ Y X, MemL2 p.per (g Y X)) (u₀ : State)
    (hu : u₀.IsWeakData p.per) (s : Solution) (hs : IsWeakSolution p T (constInput g) u₀ s)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) T) :
    Tendsto (fun t => State.edist p.per (s.state t) (s.state t₀)) (𝓝[Icc 0 T] t₀) (𝓝 0)

/-- **Existence and uniqueness of strong solutions.** For parameters in their ranges, `T > 0`, an
input `g ∈ L²(0, T; L²(Ω))` and strong initial data (`w₀ ∈ H²_per`, `w₀' ∈ H¹_per`), there is an
`Ω`-periodic strong solution on `[0, T]`, and any two strong solutions agree almost everywhere on
`(0, T) × Ω`.

Source: Shirani–Haddad–de la Llave (2017), Theorem 4.7. -/
public theorem_wanted exists_unique_strongSolution (p : Params) (hp : p.IsValid) (T : ℝ)
    (hT : 0 < T) (g : Pop → Pop → ℝ → E 2 → ℝ)
    (hg : ∀ Y X, MemLqSobolev 2 0 2 T (cell p.per) (g Y X)) (u₀ : State)
    (hu : u₀.IsStrongData p.per) :
    ∃ s : Solution, IsStrongSolution p T g u₀ s ∧
      ∀ s' : Solution, IsStrongSolution p T g u₀ s' → s.AEEq p.per T s'

/-- **Biophysical invariance.** For parameters in their ranges, `T > 0`, an input
`g ∈ L²(0, T; L²(Ω))` with `g(t) ≥ 0` almost everywhere on `Ω` for almost every `t`, and weak
initial data in the biophysical region `D_Bio`, every weak solution on `[0, T]` has `w ≥ 0` and
`(i, ∂ₜ i) ∈ D_i` almost everywhere on `Ω` at every time `t ∈ [0, T]`.

Source: Shirani–Haddad–de la Llave (2017), Propositions 5.3 and 5.6 and Remark 5.7. -/
public theorem_wanted solution_stays_in_cones (p : Params) (hp : p.IsValid) (T : ℝ) (hT : 0 < T)
    (g : Pop → Pop → ℝ → E 2 → ℝ) (hg : ∀ Y X, MemLqSobolev 2 0 2 T (cell p.per) (g Y X))
    (hg₀ : ∀ Y X, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (cell p.per),
      0 ≤ g Y X t x)
    (u₀ : State) (hu : u₀.IsWeakData p.per) (hbio : bioRegion p u₀) (s : Solution)
    (hs : IsWeakSolution p T g u₀ s) :
    ∀ t ∈ Icc (0 : ℝ) T, (∀ Y, ∀ᵐ x ∂volume.restrict (cell p.per), 0 ≤ s.w Y t x) ∧
      synapticCone p (fun Y X => s.i Y X t) (fun Y X => s.di Y X t)

/-- **The biophysical region lies in the weak phase set.** For parameters in their ranges and a
time-independent input `g` in the cone `D_g`, the weak initial data in `D_Bio` are in `D_w`.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25). -/
public theorem_wanted bioRegion_subset_weakPhaseSet (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) (u₀ : State) (hu : u₀.IsWeakData p.per)
    (hbio : bioRegion p u₀) : u₀ ∈ weakPhaseSet p g

/-- **The biophysical region with strong data lies in the strong phase set.** For parameters in
their ranges and a time-independent input `g` in the cone `D_g`, the strong initial data in `D_Bio`
are in `D_s`.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25). -/
public theorem_wanted bioRegion_subset_strongPhaseSet (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) (u₀ : State) (hu : u₀.IsStrongData p.per)
    (hbio : bioRegion p u₀) : u₀ ∈ strongPhaseSet p g

/-- **The weak phase set is nonempty.** For parameters in their ranges and a time-independent input
`g` in the cone `D_g`, `D_w` is nonempty.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25). -/
public theorem_wanted weakPhaseSet_nonempty (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) : (weakPhaseSet p g).Nonempty

/-- **The weak phase set is closed.** For parameters in their ranges and a time-independent input
`g` in the cone `D_g`, `D_w` is closed in the phase space `L² × L² × L² × H¹_per × L²`.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25), with Propositions 5.1 and 5.2. -/
public theorem_wanted weakPhaseSet_isSeqClosed (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) :
    IsSeqClosedStates p.per (weakPhaseSet p g)

/-- **The weak phase set is positively invariant.** For parameters in their ranges and a
time-independent input `g` in the cone `D_g`, the state at every time of a weak solution that starts
in `D_w` is in `D_w`.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25). -/
public theorem_wanted weakPhaseSet_positivelyInvariant (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) (u₀ : State) (hu : u₀ ∈ weakPhaseSet p g)
    (T : ℝ) (hT : 0 < T) (s : Solution) (hs : IsWeakSolution p T (constInput g) u₀ s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : s.state t ∈ weakPhaseSet p g

/-- **The strong phase set is nonempty, closed and positively invariant.** For parameters in their
ranges and a time-independent input `g` in the cone `D_g`, `D_s` is nonempty, closed in the phase
space of strong data (`State.IsStrongData`) and positively invariant under strong solutions.

Source: Shirani–Haddad–de la Llave (2017), Remark 5.7 and (5.25). -/
public theorem_wanted strongPhaseSet_nonempty_isSeqClosed_positivelyInvariant (p : Params)
    (hp : p.IsValid) (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g) :
    (strongPhaseSet p g).Nonempty ∧ IsSeqClosedStates p.per (strongPhaseSet p g) ∧
      ∀ u₀ ∈ strongPhaseSet p g, ∀ T : ℝ, 0 < T → ∀ s : Solution,
        IsStrongSolution p T (constInput g) u₀ s → ∀ t ∈ Icc (0 : ℝ) T,
          s.state t ∈ strongPhaseSet p g

/-- **A bounded absorbing set for the weak solutions.** For parameters in their ranges, a
time-independent bounded input `g` in the cone `D_g`, and `θ` with `Params.AbsorbingHyp p θ`
(`θ > 2 γ_min^{-3}` and the two inequalities (i) and (ii)), the semigroup of the weak solutions on
the weak phase set `D_w` has a bounded absorbing set.

Source: Shirani–Haddad–de la Llave (2017), Theorem 6.2. -/
public theorem_wanted exists_absorbingSet_weak (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g)
    (hgb : ∃ C : ℝ, ∀ Y X, ∀ᵐ x ∂volume.restrict (cell p.per), |g Y X x| ≤ C) (θ : ℝ)
    (hθ : p.AbsorbingHyp θ) :
    ∃ B₀ : Set State, IsAbsorbingSet p.per (fun T u s => IsWeakSolution p T (constInput g) u s)
      (weakPhaseSet p g) B₀

/-- **A bounded absorbing set for the strong solutions.** Under the hypotheses of
`exists_absorbingSet_weak`, the semigroup of the strong solutions on the strong phase set `D_s`
has a bounded absorbing set.

Source: Shirani–Haddad–de la Llave (2017), Theorem 6.3. -/
public theorem_wanted exists_absorbingSet_strong (p : Params) (hp : p.IsValid)
    (g : Pop → Pop → E 2 → ℝ) (hg : inputCone p.per g)
    (hgb : ∃ C : ℝ, ∀ Y X, ∀ᵐ x ∂volume.restrict (cell p.per), |g Y X x| ≤ C) (θ : ℝ)
    (hθ : p.AbsorbingHyp θ) :
    ∃ B₀ : Set State, IsAbsorbingSet p.per (fun T u s => IsStrongSolution p T (constInput g) u s)
      (strongPhaseSet p g) B₀

/-- **No compact global attractor in general.** There are parameters in their ranges and a
bounded input `g`, independent of time, for which the set of equilibria in the weak phase set is
not compact, and the semigroup of the weak solutions on the weak phase set has no compact global
attractor.

Source: Shirani–Haddad–de la Llave (2017), Theorem 7.5 and the discussion after it. -/
public theorem_wanted exists_noncompact_equilibria :
    ∃ p : Params, p.IsValid ∧ ∃ g : Pop → Pop → E 2 → ℝ, (∀ Y X, MemL2 p.per (g Y X)) ∧
      (∃ C : ℝ, ∀ Y X, ∀ᵐ x ∂volume.restrict (cell p.per), |g Y X x| ≤ C) ∧
      ¬ IsSeqCompactStates p.per {u | u ∈ weakPhaseSet p g ∧ IsEquilibrium p g u} ∧
      ¬ ∃ A : Set State, IsCompactGlobalAttractor p g (weakPhaseSet p g) A

end WantedExt.Biology.Neuroscience.LileyMeanFieldWanted
