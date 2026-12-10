/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.ZeroCyclesPairComparison
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Actual injective resolutions from exact pair-successor sequences

The p-th resolution object is I(SᵖV). Its original differential is
the quotient I(SᵖV) → Sᵖ⁺¹V followed by the next differential graph.
Exactness follows from the native short-complex criterion under an epic
precomposition and monic postcomposition. Over a field every resolution
object is injective by the earned pair-complex theorem.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM uC vC

namespace CategoryTheory.ShortComplex

private theorem exact_epi_precomp_mono_postcomp
    {C : Type uC} [Category.{vC} C] [Abelian C] (S : ShortComplex C)
    (hS : S.Exact) {A B : C} (a : A ⟶ S.X₁) (b : S.X₃ ⟶ B)
    [Epi a] [Mono b] :
    (ShortComplex.mk (a ≫ S.f) (S.g ≫ b) (by
      rw [Category.assoc, ← Category.assoc S.f S.g b, S.zero, zero_comp, comp_zero])).Exact := by
  let T := ShortComplex.mk (a ≫ S.f) S.g (by rw [Category.assoc, S.zero, comp_zero])
  let φ : T ⟶ S :=
    { τ₁ := a
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp only [T, Category.comp_id]
      comm₂₃ := by simp only [T, Category.id_comp, Category.comp_id] }
  have hT : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hS
  let U := ShortComplex.mk T.f (T.g ≫ b) (by
    rw [← Category.assoc, T.zero, zero_comp])
  let ψ : T ⟶ U :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := b
      comm₁₂ := by simp only [U, Category.comp_id, Category.id_comp]
      comm₂₃ := by simp only [U, Category.id_comp] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mp hT

end CategoryTheory.ShortComplex

namespace CochainComplex

variable {R : Type uR} [Ring R]

/-- The actual finite iterates of the exact signed successor functor. -/
def successorIterateFunctor : ℕ →
    (CochainComplex (ModuleCat.{uM} R) ℕ ⥤ CochainComplex (ModuleCat.{uM} R) ℕ)
  | 0 => 𝟭 _
  | p + 1 => successorIterateFunctor p ⋙ successorFunctor

/-- The actual successive object of the resolution construction. -/
abbrev successorIterate (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :=
  (successorIterateFunctor p).obj V

instance successorIterateFunctor_additive (p : ℕ) :
    (successorIterateFunctor (R := R) p).Additive := by
  induction p with
  | zero => dsimp only [successorIterateFunctor]; infer_instance
  | succ p ih =>
    letI := ih
    dsimp only [successorIterateFunctor]
    infer_instance

instance successorIterateFunctor_preservesHomology (p : ℕ) :
    Functor.PreservesHomology (successorIterateFunctor (R := R) p) := by
  induction p with
  | zero => dsimp only [successorIterateFunctor]; infer_instance
  | succ p ih =>
    letI := ih
    dsimp only [successorIterateFunctor]
    infer_instance

instance successorIterateFunctor_preservesFiniteLimits (p : ℕ) :
    PreservesFiniteLimits (successorIterateFunctor (R := R) p) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance successorIterateFunctor_preservesFiniteColimits (p : ℕ) :
    PreservesFiniteColimits (successorIterateFunctor (R := R) p) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The actual pair-resolution cochain complex. No chosen abstract
injective resolution enters its objects or maps. -/
def pairResolutionComplex (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℕ :=
  CochainComplex.of (fun p => injectivePairComplex (successorIterate V p))
    (fun p => injectivePairComplexQuotient (successorIterate V p) ≫
      injectivePairComplexInclusion (successorIterate V (p + 1))) (fun p => by
      rw [Category.assoc, injectivePairComplexInclusion_quotient_assoc, comp_zero])

/-- Every original adjacent differential is the quotient followed by
the next actual graph inclusion. -/
@[simp]
theorem pairResolutionComplex_d (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :
    (pairResolutionComplex V).d p (p + 1) =
      injectivePairComplexQuotient (successorIterate V p) ≫
        injectivePairComplexInclusion (successorIterate V (p + 1)) := by
  simp only [pairResolutionComplex, CochainComplex.of_d]

/-- The explicit resolution is an actual functor on the original
module cochain-complex category. Its differential squares use the
natural graph and quotient maps of the exact successor sequence. -/
def pairResolutionFunctor : CochainComplex (ModuleCat.{uM} R) ℕ ⥤
    CochainComplex (CochainComplex (ModuleCat.{uM} R) ℕ) ℕ where
  obj := pairResolutionComplex
  map {V W} f := CochainComplex.ofHom
    (fun p => (injectivePairFunctor (R := R)).map ((successorIterateFunctor p).map f)) (fun p => by
      rw [pairResolutionComplex_d, pairResolutionComplex_d]
      dsimp only [successorIterate, successorIterateFunctor,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
      rw [← Category.assoc, injectivePairComplexQuotient_naturality, Category.assoc,
        injectivePairFunctorUnit.naturality, ← Category.assoc])
  map_id V := by
    ext p
    simp only [CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
  map_comp f g := by
    ext p
    simp only [CategoryTheory.Functor.map_comp, HomologicalComplex.comp_f]

/-- Each actual resolution-degree functor is the finite successor
iterate followed by the exact pair functor. -/
theorem pairResolutionFunctor_eval (p : ℕ) :
    pairResolutionFunctor (R := R) ⋙
        HomologicalComplex.eval (CochainComplex (ModuleCat.{uM} R) ℕ) (.up ℕ) p =
      successorIterateFunctor p ⋙ injectivePairFunctor := rfl

instance pairResolutionFunctor_additive : (pairResolutionFunctor (R := R)).Additive where
  map_add := by
    intro V W f g
    ext p
    simp only [CategoryTheory.Functor.map_add, HomologicalComplex.add_f_apply]

/-- The entire actual resolution functor is exact, because every
original resolution-degree functor is an exact finite successor/pair
composite. This earns the CE boundary/homology-row compatibility input. -/
theorem pairResolutionFunctor_map_shortExact
    (S : ShortComplex (CochainComplex (ModuleCat.{uM} R) ℕ)) (hS : S.ShortExact) :
    (S.map (pairResolutionFunctor (R := R))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro p
  change (S.map (successorIterateFunctor p ⋙ injectivePairFunctor)).ShortExact
  exact hS.map (successorIterateFunctor p ⋙ injectivePairFunctor)

instance pairResolutionFunctor_preservesHomology :
    Functor.PreservesHomology (pairResolutionFunctor (R := R)) :=
  ((Functor.exact_tfae (pairResolutionFunctor (R := R))).out 1 3).mp
    (fun S hS => pairResolutionFunctor_map_shortExact S hS)

instance pairResolutionFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (pairResolutionFunctor (R := R)) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance pairResolutionFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (pairResolutionFunctor (R := R)) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The original graph augmentation kills the first actual resolution
differential. -/
theorem pairResolutionComplex_augmentation_zero (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    injectivePairComplexInclusion V ≫ (pairResolutionComplex V).d 0 1 = 0 := by
  rw [pairResolutionComplex_d]
  change injectivePairComplexInclusion V ≫
    (injectivePairComplexQuotient V ≫ injectivePairComplexInclusion (successorComplex V)) = 0
  rw [injectivePairComplexInclusion_quotient_assoc]

/-- The actual original augmentation from the degree-zero single
complex, using the native single-complex universal property. -/
def pairResolutionUnit (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (CochainComplex.single₀ (CochainComplex (ModuleCat.{uM} R) ℕ)).obj V ⟶
      pairResolutionComplex V :=
  (CochainComplex.fromSingle₀Equiv (pairResolutionComplex V) V).symm
    ⟨injectivePairComplexInclusion V, pairResolutionComplex_augmentation_zero V⟩

/-- The native augmentation keeps the actual graph map in degree zero. -/
@[simp]
theorem pairResolutionUnit_f_zero (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (pairResolutionUnit V).f 0 = injectivePairComplexInclusion V :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The exact resolution keeps the actual original graph augmentation
naturally, rather than selecting independent resolution maps. -/
def pairResolutionFunctorUnit :
    CochainComplex.single₀ (CochainComplex (ModuleCat.{uM} R) ℕ) ⟶ pairResolutionFunctor where
  app := pairResolutionUnit
  naturality := by
    intro V W f
    apply (CochainComplex.fromSingle₀Equiv (pairResolutionComplex W) V).injective
    apply Subtype.ext
    change (((CochainComplex.single₀ (CochainComplex (ModuleCat.{uM} R) ℕ)).map f) ≫
        pairResolutionUnit W).f 0 =
      (pairResolutionUnit V ≫ (pairResolutionFunctor (R := R)).map f).f 0
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      CochainComplex.single₀_map_f_zero, pairResolutionUnit_f_zero, pairResolutionUnit_f_zero]
    change f ≫ injectivePairComplexInclusion W =
      injectivePairComplexInclusion V ≫ (injectivePairFunctor (R := R)).map f
    exact injectivePairFunctorUnit.naturality f

/-- The augmentation and the first differential form the original
resolution's first short complex. -/
def pairResolutionFirstSegment (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{uM} R) ℕ) :=
  ShortComplex.mk (injectivePairComplexInclusion V) ((pairResolutionComplex V).d 0 1)
    (pairResolutionComplex_augmentation_zero V)

/-- Exactness at the first resolution object is earned from the actual
pair-successor sequence and the monic next graph. -/
theorem pairResolutionFirstSegment_exact (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (pairResolutionFirstSegment V).Exact := by
  let S := injectivePairSuccessorShortComplex V
  have hS := injectivePairSuccessorShortComplex_shortExact V
  letI := injectivePairComplexInclusion_mono (successorComplex V)
  have h := CategoryTheory.ShortComplex.exact_epi_precomp_mono_postcomp S hS.exact
    (𝟙 V) (injectivePairComplexInclusion (successorComplex V))
  simpa only [pairResolutionFirstSegment, pairResolutionComplex_d,
    injectivePairSuccessorShortComplex, Category.id_comp] using h

/-- Every positive resolution degree is exact, using the original
epic quotient and monic graph maps. -/
theorem pairResolutionComplex_exactAt_succ
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) (p : ℕ) :
    (pairResolutionComplex V).ExactAt (p + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) ((p + 1) + 1) (by simp) (by simp)]
  let S := injectivePairSuccessorShortComplex (successorIterate V (p + 1))
  have hS := injectivePairSuccessorShortComplex_shortExact (successorIterate V (p + 1))
  letI := (injectivePairSuccessorShortComplex_shortExact (successorIterate V p)).epi_g
  letI := injectivePairComplexInclusion_mono (successorIterate V ((p + 1) + 1))
  have h := CategoryTheory.ShortComplex.exact_epi_precomp_mono_postcomp S hS.exact
    (injectivePairComplexQuotient (successorIterate V p))
    (injectivePairComplexInclusion (successorIterate V ((p + 1) + 1)))
  simpa only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor',
    pairResolutionComplex_d, injectivePairSuccessorShortComplex] using h

/-- The original augmentation is a genuine quasi-isomorphism in every
degree, by first exactness and positive-degree exactness of this same complex. -/
theorem pairResolutionUnit_quasiIso (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    QuasiIso (pairResolutionUnit V) := by
  constructor
  intro p
  cases p with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).mpr
        ⟨pairResolutionFirstSegment_exact V, injectivePairComplexInclusion_mono V⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp only [pairResolutionFirstSegment, pairResolutionUnit_f_zero,
          Category.id_comp, Category.comp_id])
        (by simp only [pairResolutionFirstSegment, Category.id_comp, Category.comp_id])
    all_goals rfl
  | succ p =>
    rw [quasiIsoAt_iff_exactAt]
    · exact pairResolutionComplex_exactAt_succ V p
    · exact CochainComplex.exactAt_succ_single_obj _ _

section Field

variable {k : Type uR} [Field k]

/-- The explicit pair-successor construction is an actual native
injective resolution over a field. Every field is earned from its concrete
objects, maps and exactness; no projectivity or resolution oracle is an input. -/
def pairInjectiveResolution (V : CochainComplex (ModuleCat.{uM} k) ℕ) :
    InjectiveResolution V where
  cocomplex := pairResolutionComplex V
  injective p := injectivePairComplex_injective_over_field (successorIterate V p)
  ι := pairResolutionUnit V
  quasiIso := pairResolutionUnit_quasiIso V

end Field

end CochainComplex
