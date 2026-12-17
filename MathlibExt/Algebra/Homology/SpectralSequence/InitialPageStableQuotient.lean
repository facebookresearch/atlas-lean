/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# The genuine initial-page quotient after differential stabilization

Zero outgoing differentials make each later cycle pullback inclusion an
isomorphism. Zero incoming differentials make each later homology quotient
an isomorphism. Thus both original subobject towers are constant from the
same offset, and their actual intersection/union quotient is that native
page. No infinity outcome is supplied as a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (S : SpectralSequence C c r₀) (i : κ)

/-- The actual cycles inclusion is invertible when its original
outgoing differential is zero. -/
theorem initialPageCycleSubobject_succ_eq (k : ℕ)
    (hout : ((S.page (r₀ + k) (by omega)).sc i).g = 0) :
    initialPageCycleSubobject S i (k + 1) = initialPageCycleSubobject S i k := by
  let V := S.page (r₀ + k) (by omega)
  let s := initialPageStage S i k
  letI : IsIso (V.iCycles i) := ShortComplex.isIso_iCycles (V.sc i) hout
  letI : IsIso (pullback.fst s.proj (V.iCycles i)) := inferInstance
  letI : Mono s.incl := s.mono_incl
  change Subobject.mk (pullback.fst s.proj (V.iCycles i) ≫ s.incl) = Subobject.mk s.incl
  exact Subobject.mk_eq_mk_of_comm _ _ (asIso (pullback.fst s.proj (V.iCycles i))) rfl

/-- The actual next boundary kernel equals the original boundary
kernel when the incoming homology quotient is invertible. -/
theorem initialPageBoundarySubobject_succ_eq (k : ℕ)
    (hin : ((S.page (r₀ + k) (by omega)).sc i).f = 0) :
    initialPageBoundarySubobject S i (k + 1) = initialPageBoundarySubobject S i k := by
  let V := S.page (r₀ + k) (by omega)
  let s := initialPageStage S i k
  let t := initialPageStage S i (k + 1)
  letI : IsIso (V.homologyπ i) := ShortComplex.isIso_homologyπ (V.sc i) hin
  let e := (S.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega)).hom
  have hzero : kernel.ι t.proj ≫ pullback.snd s.proj (V.iCycles i) = 0 := by
    apply (cancel_mono (V.homologyπ i ≫ e)).mp
    simpa only [t, s, V, initialPageStage, Category.assoc, comp_zero, zero_comp] using
      kernel.condition t.proj
  have hkernel : (kernel.ι t.proj ≫ pullback.fst s.proj (V.iCycles i)) ≫ s.proj = 0 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hzero, zero_comp]
  let f := kernel.lift s.proj (kernel.ι t.proj ≫ pullback.fst s.proj (V.iCycles i)) hkernel
  letI : Mono s.incl := s.mono_incl
  letI : Mono t.incl := t.mono_incl
  apply le_antisymm
  · apply Subobject.mk_le_mk_of_comm f
    change f ≫ kernel.ι s.proj ≫ s.incl =
      kernel.ι t.proj ≫ (pullback.fst s.proj (V.iCycles i) ≫ s.incl)
    rw [← Category.assoc, kernel.lift_ι, Category.assoc]
  · exact initialPageBoundarySubobject_monotone S i (by omega)

theorem initialPageCycleSubobject_eq_of_stableOffset (N : ℕ)
    (hout : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).g = 0)
    (k : ℕ) (hk : N ≤ k) :
    initialPageCycleSubobject S i k = initialPageCycleSubobject S i N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.add_succ, initialPageCycleSubobject_succ_eq S i (N + m) (hout _ (by omega)), ih]

theorem initialPageBoundarySubobject_eq_of_stableOffset (N : ℕ)
    (hin : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).f = 0)
    (k : ℕ) (hk : N ≤ k) :
    initialPageBoundarySubobject S i k = initialPageBoundarySubobject S i N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.add_succ, initialPageBoundarySubobject_succ_eq S i (N + m) (hin _ (by omega)), ih]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

theorem initialPageCyclesInfinity_eq_of_stableOffset (N : ℕ)
    (hout : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).g = 0) :
    initialPageCyclesInfinity S i = initialPageCycleSubobject S i N := by
  apply le_antisymm
  · exact iInf_le _ N
  · apply le_iInf
    intro k
    by_cases hk : N ≤ k
    · exact (initialPageCycleSubobject_eq_of_stableOffset S i N hout k hk).ge
    · exact initialPageCycleSubobject_antitone S i (by omega)

theorem initialPageBoundariesInfinity_eq_of_stableOffset (N : ℕ)
    (hin : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).f = 0) :
    initialPageBoundariesInfinity S i = initialPageBoundarySubobject S i N := by
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : N ≤ k
    · exact (initialPageBoundarySubobject_eq_of_stableOffset S i N hin k hk).le
    · exact initialPageBoundarySubobject_monotone S i (by omega)
  · exact le_iSup _ N

/-- The original genuine infinity quotient is the same native page at
an earned common differential-stability offset. -/
def initialPageInfinityIsoAtStableOffset (N : ℕ)
    (hin : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).f = 0)
    (hout : ∀ k : ℕ, N ≤ k → ((S.page (r₀ + k) (by omega)).sc i).g = 0) :
    initialPageInfinity S i ≅ (S.page (r₀ + N) (by omega)).X i :=
  eqToIso (by
    simp only [initialPageInfinity,
      initialPageCyclesInfinity_eq_of_stableOffset S i N hout,
      initialPageBoundariesInfinity_eq_of_stableOffset S i N hin]) ≪≫
    initialPageSubobjectQuotientIso S i N

end CategoryTheory.SpectralSequence
