/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.InjectivePairComplex

/-!
# The exact successor sequence of the native pair complex

The original differential graph gives the short exact sequence
V → I(V) → S(V), where S(V)ⁿ=Vⁿ⁺¹ and d_S=−d_V. Both I and S are
actual exact functors, and both maps of the sequence are natural. The
quotient map is (x,y) ↦ y−d_V x. These constructions give the signed
successive objects needed by an explicit injective-resolution functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace CochainComplex

variable {R : Type uR} [Ring R]

/-- The actual nonnegative successor complex, retaining the original
next objects and the negative original differential. -/
def successorComplex (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    CochainComplex (ModuleCat.{uM} R) ℕ :=
  CochainComplex.of (fun n => V.X (n + 1))
    (fun n => -V.d (n + 1) ((n + 1) + 1)) (fun n => by
      rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, V.d_comp_d])

/-- The same successor construction is an actual additive functor. -/
def successorFunctor : CochainComplex (ModuleCat.{uM} R) ℕ ⥤
    CochainComplex (ModuleCat.{uM} R) ℕ where
  obj := successorComplex
  map {V W} f := CochainComplex.ofHom (fun n => f.f (n + 1)) (fun n => by
    simp only [successorComplex, CochainComplex.of_d]
    rw [Preadditive.comp_neg, Preadditive.neg_comp, f.comm])
  map_id V := by ext n; rfl
  map_comp f g := by ext n; rfl

instance successorFunctor_additive : (successorFunctor (R := R)).Additive where
  map_add := by intro V W f g; ext n; rfl

/-- Exactness of the successor functor is inherited from the original
degree-(n+1) short exact sequences. -/
theorem successorFunctor_map_shortExact
    (S : ShortComplex (CochainComplex (ModuleCat.{uM} R) ℕ)) (hS : S.ShortExact) :
    (S.map (successorFunctor (R := R))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change (S.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) (n + 1))).ShortExact
  exact hS.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) (n + 1))

instance successorFunctor_preservesHomology :
    Functor.PreservesHomology (successorFunctor (R := R)) :=
  ((Functor.exact_tfae (successorFunctor (R := R))).out 1 3).mp
    (fun S hS => successorFunctor_map_shortExact S hS)

instance successorFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (successorFunctor (R := R)) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance successorFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (successorFunctor (R := R)) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- The actual quotient of the differential graph is the signed
successor complex. The sign is required by its chain-map square. -/
def injectivePairComplexQuotient (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    injectivePairComplex V ⟶ successorComplex V :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom
    (LinearMap.snd R (V.X n) (V.X (n + 1)) -
      (V.d n (n + 1)).hom.comp (LinearMap.fst R (V.X n) (V.X (n + 1))))) (fun n => by
    simp only [injectivePairComplex, successorComplex, CochainComplex.of_d]
    apply ModuleCat.hom_ext_iff.mpr
    refine LinearMap.ext (fun x => ?_)
    change -(V.d (n + 1) ((n + 1) + 1) (x.2 - V.d n (n + 1) x.1)) =
      0 - V.d (n + 1) ((n + 1) + 1) x.2
    have hx : V.d (n + 1) ((n + 1) + 1) (V.d n (n + 1) x.1) = 0 := by
      simpa only [ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (V.d_comp_d n (n + 1) ((n + 1) + 1)) x.1
    rw [map_sub, hx, sub_zero, zero_sub])

/-- The quotient map keeps its exact original two coordinates. -/
theorem injectivePairComplexQuotient_apply (V : CochainComplex (ModuleCat.{uM} R) ℕ)
    (n : ℕ) (x : (injectivePairComplex V).X n) :
    (injectivePairComplexQuotient V).f n x = x.2 - V.d n (n + 1) x.1 := rfl

/-- The graph inclusion keeps the actual original differential. -/
theorem injectivePairComplexInclusion_apply (V : CochainComplex (ModuleCat.{uM} R) ℕ)
    (n : ℕ) (x : V.X n) :
    (injectivePairComplexInclusion V).f n x = (x, V.d n (n + 1) x) := rfl

/-- The graph followed by its actual quotient is zero. -/
@[reassoc]
theorem injectivePairComplexInclusion_quotient (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    injectivePairComplexInclusion V ≫ injectivePairComplexQuotient V = 0 := by
  ext n
  apply ModuleCat.hom_ext_iff.mpr
  refine LinearMap.ext (fun x => ?_)
  change V.d n (n + 1) x - V.d n (n + 1) x = 0
  exact sub_self _

/-- The original graph and quotient maps form a short complex of actual
cochain complexes. -/
def injectivePairSuccessorShortComplex (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{uM} R) ℕ) :=
  ShortComplex.mk (injectivePairComplexInclusion V) (injectivePairComplexQuotient V)
    (injectivePairComplexInclusion_quotient V)

/-- The original graph/quotient sequence is short exact. Its degreewise
kernel and the quotient's surjectivity are both proved from the actual
linear maps, without a supplied splitting. -/
theorem injectivePairSuccessorShortComplex_shortExact
    (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    (injectivePairSuccessorShortComplex V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (injectivePairSuccessorShortComplex V).map
    (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) n)
  change T.ShortExact
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff T).mpr
    intro x hx
    change x.2 - V.d n (n + 1) x.1 = 0 at hx
    refine ⟨x.1, ?_⟩
    change (x.1, V.d n (n + 1) x.1) = x
    exact Prod.ext rfl (sub_eq_zero.mp hx).symm
  · exact mono_of_mono_fac (injectivePairComplexInclusion_first V n)
  · apply (ModuleCat.epi_iff_surjective T.g).mpr
    intro x
    refine ⟨(0, x), ?_⟩
    change x - V.d n (n + 1) 0 = x
    rw [map_zero, sub_zero]

/-- The same quotient map is natural for the actual exact pair and
successor functors, with the original cochain-map square retained. -/
theorem injectivePairComplexQuotient_naturality
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) :
    (injectivePairFunctor (R := R)).map f ≫ injectivePairComplexQuotient W =
      injectivePairComplexQuotient V ≫ (successorFunctor (R := R)).map f := by
  ext n
  apply ModuleCat.hom_ext_iff.mpr
  refine LinearMap.ext (fun x => ?_)
  change (injectivePairComplexQuotient W).f n
      (((injectivePairFunctor (R := R)).map f).f n x) =
    f.f (n + 1) ((injectivePairComplexQuotient V).f n x)
  rw [injectivePairFunctor_map_f_apply, injectivePairComplexQuotient_apply,
    injectivePairComplexQuotient_apply]
  have h : W.d n (n + 1) (f.f n x.1) = f.f (n + 1) (V.d n (n + 1) x.1) := by
    simpa only [ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom (f.comm n (n + 1)) x.1
  rw [map_sub, h]

/-- The exact objectwise quotients form an actual natural transformation. -/
def injectivePairFunctorQuotient : injectivePairFunctor (R := R) ⟶ successorFunctor where
  app := injectivePairComplexQuotient
  naturality := by
    intro V W f
    exact injectivePairComplexQuotient_naturality f

end CochainComplex
