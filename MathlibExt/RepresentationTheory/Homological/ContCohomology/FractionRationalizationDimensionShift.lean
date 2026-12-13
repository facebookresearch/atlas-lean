/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.FractionRationalizationAcyclic
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
meta import Lean.Elab.Tactic.Omega

/-!
# Dimension shifting through rationalization

Rationalization acyclicity makes the connecting map
`H^n(coker(map)) → H^(n+1)(M/torsion)` an isomorphism for `n > 0`.
If the torsion and cokernel cohomology vanish above `c`, the two rationalization
exact sequences imply that the cohomology of `M` vanishes above `c + 1`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uK v w

namespace TopRep.FractionRationalization

variable {R : Type uR} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {K : Type uK} [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]
  (M : TopRep.{max uK w} R G) [DiscreteTopology M]
  (hM : ∀ m : M, IsOpen {g : G | M.ρ g m = m})

/-- The connecting map of the rationalization sequence is an isomorphism in positive degrees. -/
def cokernelToQuotientDimensionShiftIso (n : ℕ) (hn : 0 < n) :
    (continuousCohomology n (cokernelObject (K := K) M)).toModuleCat ≅
      (continuousCohomology (n + 1) (quotientObject (K := K) M)).toModuleCat := by
  cases n with
  | zero => omega
  | succ m =>
      let hS := rationalSequence_contShortExact (K := K) M hM
      letI : IsIso (ContinuousCohomology.δ hS (m + 1) (m + 1 + 1) rfl) :=
        ContinuousCohomology.isIso_δ_of_isZero hS (m + 1)
          (rationalObject_continuousCohomology_isZero (K := K) M hM m)
          (rationalObject_continuousCohomology_isZero (K := K) M hM (m + 1))
      exact asIso (ContinuousCohomology.δ hS (m + 1) (m + 1 + 1) rfl)

/-- The dimension-shift isomorphism uses the connecting map of the long exact sequence. -/
theorem cokernelToQuotientDimensionShiftIso_hom (n : ℕ) (hn : 0 < n) :
    (cokernelToQuotientDimensionShiftIso (K := K) M hM n hn).hom =
      ContinuousCohomology.δ (rationalSequence_contShortExact (K := K) M hM) n (n + 1) rfl := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Bounds on torsion and cokernel cohomology give a bound on the coefficient cohomology. -/
theorem continuousCohomology_isZero_of_torsion_bounds
    (c : ℕ)
    (hTor : ∀ q : ℕ, c < q →
      IsZero (continuousCohomology q (torsionObject (K := K) M)).toModuleCat)
    (hCoker : ∀ q : ℕ, c < q →
      IsZero (continuousCohomology q (cokernelObject (K := K) M)).toModuleCat)
    (q : ℕ) (hq : c + 1 < q) :
    IsZero (continuousCohomology q M).toModuleCat := by
  cases q with
  | zero => omega
  | succ n =>
      have hn : 0 < n := by omega
      have hN : IsZero (continuousCohomology (n + 1) (quotientObject (K := K) M)).toModuleCat :=
        (cokernelToQuotientDimensionShiftIso (K := K) M hM n hn).isZero_iff.mp
          (hCoker n (by omega))
      let S := torsionSequence (K := K) M
      let E := ContinuousCohomology.mapShortComplex₂ S (n + 1)
      have hE : E.Exact := ContinuousCohomology.mapShortComplex₂_exact
        (torsionSequence_contShortExact (K := K) M hM) (n + 1)
      exact hE.isZero_X₂ ((hTor (n + 1) (by omega)).eq_of_src E.f 0)
        (hN.eq_of_tgt E.g 0)

end TopRep.FractionRationalization
