/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.ProjectiveAugmentationHomotopy
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Relative homotopies of strict projective comparisons

Two strict comparisons with the same endpoint components have a middle
difference that vanishes on the source inclusion and after the target
projection. Exactness factors this difference through the source quotient
and target kernel. If the comparisons agree after the middle augmentation,
the factor vanishes after the quasi-isomorphic left augmentation.

For a short exact source row with projective middle terms and degreewise
retractions of its inclusion, native splittings make the right terms
retracts of the middle terms. Their projectivity therefore follows from
the given source data. The existing projective quasi-isomorphism comparison
then gives a null homotopy of the factor. Composing its components with the
source projection and target inclusion gives a middle homotopy whose
restrictions at both endpoints are exactly zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem projective_right_of_degreewise_retractions
    (S : ShortComplex (ChainComplex C ℕ)) (hS : S.ShortExact)
    [∀ n, Projective (S.X₂.X n)]
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n)) (n : ℕ) :
    Projective (S.X₃.X n) := by
  let Sn := S.map (eval C (ComplexShape.down ℕ) n)
  have hSn : Sn.ShortExact := hS.map_of_exact (eval C (ComplexShape.down ℕ) n)
  let s : Sn.Splitting := ShortComplex.Splitting.ofExactOfRetraction Sn
    hSn.exact (r n) (hr n) hSn.epi_g
  let R : Retract (S.X₃.X n) (S.X₂.X n) :=
    { i := s.s
      r := S.g.f n
      retract := s.s_g }
  exact R.projective

/-- Let `S,T` be short complexes of nonnegative chain complexes in an abelian
category. Suppose `S` is short exact, its middle terms are projective, and
its inclusion has the specified degreewise retractions. Suppose `T` is
exact with monic inclusion. Let `ρ : T.X₁ → Y[0]` be a quasi-isomorphism and
let `τ : T.X₂ → Z[0]` satisfy `T.f ≫ τ = ρ ≫ single₀(m)`, where
`single₀(m)` is monic.

For strict comparison morphisms `a,b : S → T` with the same left and right
components and with `a.τ₂ ≫ τ = b.τ₂ ≫ τ`, construct a homotopy between
their middle maps. Its components vanish after precomposition with the
source inclusion and after postcomposition with the target projection.
Right-term projectivity of `S` is earned from the given native degreewise
splittings. Only source projectivity and the stated target exactness and
augmentation hypotheses are used. -/
theorem exists_relative_homotopy_of_strict_comparisons
    (S T : ShortComplex (ChainComplex C ℕ)) (hS : S.ShortExact)
    (hT : T.Exact) [Mono T.f] [∀ n, Projective (S.X₂.X n)]
    (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n)
    (hr : ∀ n, S.f.f n ≫ r n = 𝟙 (S.X₁.X n))
    {Y Z : C} (ρ : T.X₁ ⟶ (single₀ C).obj Y) [QuasiIso ρ]
    (m : Y ⟶ Z) [Mono ((single₀ C).map m)]
    (τ : T.X₂ ⟶ (single₀ C).obj Z)
    (hτ : T.f ≫ τ = ρ ≫ (single₀ C).map m)
    (a b : S ⟶ T) (hleft : a.τ₁ = b.τ₁) (hright : a.τ₃ = b.τ₃)
    (haug : a.τ₂ ≫ τ = b.τ₂ ≫ τ) :
    ∃ H : Homotopy a.τ₂ b.τ₂,
      (∀ i j, S.f.f i ≫ H.hom i j = 0) ∧
      (∀ i j, H.hom i j ≫ T.g.f j = 0) := by
  haveI : Epi S.g := hS.epi_g
  letI : ∀ n, Projective (S.X₃.X n) := fun n =>
    projective_right_of_degreewise_retractions S hS r hr n
  let d : S.X₂ ⟶ T.X₂ := a.τ₂ - b.τ₂
  have hdg : d ≫ T.g = 0 := by
    dsimp only [d]
    rw [Preadditive.sub_comp, a.comm₂₃, b.comm₂₃, hright, sub_self]
  have hfd : S.f ≫ d = 0 := by
    dsimp only [d]
    rw [Preadditive.comp_sub, ← a.comm₁₂, ← b.comm₁₂, hleft, sub_self]
  let k : S.X₂ ⟶ T.X₁ := hT.lift d hdg
  have hk : k ≫ T.f = d := hT.lift_f d hdg
  have hfk : S.f ≫ k = 0 := by
    apply (cancel_mono T.f).1
    calc
      (S.f ≫ k) ≫ T.f = S.f ≫ d := by rw [Category.assoc, hk]
      _ = 0 := hfd
      _ = (0 : S.X₁ ⟶ T.X₁) ≫ T.f := (CategoryTheory.Limits.zero_comp).symm
  let q : S.X₃ ⟶ T.X₁ := hS.exact.desc k hfk
  have hq : S.g ≫ q = k := hS.exact.g_desc k hfk
  have hdτ : d ≫ τ = 0 := by
    dsimp only [d]
    rw [Preadditive.sub_comp, haug, sub_self]
  have hkρ : k ≫ ρ = 0 := by
    apply (cancel_mono ((single₀ C).map m)).1
    calc
      (k ≫ ρ) ≫ (single₀ C).map m = k ≫ (T.f ≫ τ) := by
        rw [Category.assoc, hτ]
      _ = d ≫ τ := by rw [← Category.assoc, hk]
      _ = 0 := hdτ
      _ = (0 : S.X₂ ⟶ (single₀ C).obj Y) ≫ (single₀ C).map m :=
        (CategoryTheory.Limits.zero_comp).symm
  have hqρ : q ≫ ρ = 0 := by
    apply (cancel_epi S.g).1
    calc
      S.g ≫ (q ≫ ρ) = k ≫ ρ := by rw [← Category.assoc, hq]
      _ = 0 := hkρ
      _ = S.g ≫ (0 : S.X₃ ⟶ (single₀ C).obj Y) := (CategoryTheory.Limits.comp_zero).symm
  let hq0 : Homotopy q 0 := projectiveHomotopyOfCompQuasiIso ρ inferInstance q 0
    (hqρ.trans (CategoryTheory.Limits.zero_comp).symm)
  let H : ∀ i j, S.X₂.X i ⟶ T.X₂.X j :=
    fun i j => (S.g.f i ≫ hq0.hom i j) ≫ T.f.f j
  have hHzero : ∀ i j, ¬ (ComplexShape.down ℕ).Rel j i → H i j = 0 := by
    intro i j hij
    dsimp only [H]
    rw [hq0.zero i j hij, comp_zero, zero_comp]
  have hqnull : q = Homotopy.nullHomotopicMap hq0.hom := by
    simpa only [sub_zero] using hq0.sub_eq_nullHomotopicMap
  have hd : (S.g ≫ q) ≫ T.f = a.τ₂ - b.τ₂ := by rw [hq, hk]
  have hboundary : a.τ₂ - b.τ₂ = Homotopy.nullHomotopicMap H := by
    calc
      a.τ₂ - b.τ₂ = (S.g ≫ q) ≫ T.f := hd.symm
      _ = (S.g ≫ Homotopy.nullHomotopicMap hq0.hom) ≫ T.f :=
        congrArg (fun t => (S.g ≫ t) ≫ T.f) hqnull
      _ = Homotopy.nullHomotopicMap H := by
        rw [Homotopy.comp_nullHomotopicMap, Homotopy.nullHomotopicMap_comp]
  let hdiff : Homotopy (a.τ₂ - b.τ₂) 0 :=
    { hom := H
      zero := hHzero
      comm := fun i => by
        simpa only [Homotopy.nullHomotopicMap, HomologicalComplex.zero_f, add_zero] using
          HomologicalComplex.congr_hom hboundary i }
  let h : Homotopy a.τ₂ b.τ₂ := Homotopy.equivSubZero.symm hdiff
  refine ⟨h, ?_, ?_⟩
  · intro i j
    change S.f.f i ≫ ((S.g.f i ≫ hq0.hom i j) ≫ T.f.f j) = 0
    have hs : S.f.f i ≫ S.g.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom S.zero i
    rw [← Category.assoc, ← Category.assoc, hs, zero_comp, zero_comp]
  · intro i j
    change ((S.g.f i ≫ hq0.hom i j) ≫ T.f.f j) ≫ T.g.f j = 0
    have ht : T.f.f j ≫ T.g.f j = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        HomologicalComplex.congr_hom T.zero j
    rw [Category.assoc, ht, comp_zero]

end ChainComplex
