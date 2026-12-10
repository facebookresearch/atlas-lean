/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Ideal.Basic

/-!
# An explicit injective pair complex

For a nonnegative cochain complex V, the pair complex has degree-n term
Vⁿ × Vⁿ⁺¹ and differential (x,y) ↦ (y,0). A map into it is determined
by its first components in every degree. Componentwise injectivity
therefore gives injectivity of the pair complex in the category of
cochain complexes. The graph x ↦ (x,d x) is an actual monomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace CochainComplex

variable {R : Type uR} [Ring R]

private def pairDifferential (V : CochainComplex (ModuleCat.{uM} R) ℕ) (n : ℕ) :
    ModuleCat.of R (V.X n × V.X (n + 1)) ⟶
      ModuleCat.of R (V.X (n + 1) × V.X ((n + 1) + 1)) :=
  ModuleCat.ofHom ((LinearMap.inl R (V.X (n + 1)) (V.X ((n + 1) + 1))).comp
    (LinearMap.snd R (V.X n) (V.X (n + 1))))

/-- The actual pair complex, with no boundedness condition on V. -/
def injectivePairComplex (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    CochainComplex (ModuleCat.{uM} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (V.X n × V.X (n + 1)))
    (pairDifferential V) (fun n => by
      apply ModuleCat.hom_ext_iff.mpr
      exact LinearMap.ext (fun x => rfl))

/-- The first degreewise projection of the same actual pair complex. -/
def injectivePairComplexFirst (V : CochainComplex (ModuleCat.{uM} R) ℕ) (n : ℕ) :
    (injectivePairComplex V).X n ⟶ V.X n :=
  ModuleCat.ofHom (LinearMap.fst R (V.X n) (V.X (n + 1)))

/-- Arbitrary first components determine an actual chain map into the
pair complex. The second component is earned from the source differential. -/
def injectivePairComplexLift (V X : CochainComplex (ModuleCat.{uM} R) ℕ)
    (a : ∀ n, X.X n ⟶ V.X n) : X ⟶ injectivePairComplex V :=
  CochainComplex.ofHom
    (fun n => ModuleCat.ofHom ((a n).hom.prod
      ((a (n + 1)).hom.comp (X.d n (n + 1)).hom))) (fun n => by
      simp only [injectivePairComplex, CochainComplex.of_d]
      apply ModuleCat.hom_ext_iff.mpr
      refine LinearMap.ext (fun x => ?_)
      change (a (n + 1) (X.d n (n + 1) x), 0) =
        (a (n + 1) (X.d n (n + 1) x),
          a ((n + 1) + 1) (X.d (n + 1) ((n + 1) + 1) (X.d n (n + 1) x)))
      apply Prod.ext rfl
      have hx : X.d (n + 1) ((n + 1) + 1) (X.d n (n + 1) x) = 0 := by
        simpa only [ConcreteCategory.comp_apply] using
          ConcreteCategory.congr_hom (X.d_comp_d n (n + 1) ((n + 1) + 1)) x
      rw [hx, map_zero])

/-- The lift retains every given first component. -/
@[reassoc]
theorem injectivePairComplexLift_first (V X : CochainComplex (ModuleCat.{uM} R) ℕ)
    (a : ∀ n, X.X n ⟶ V.X n) (n : ℕ) :
    (injectivePairComplexLift V X a).f n ≫ injectivePairComplexFirst V n = a n := by
  apply ModuleCat.hom_ext_iff.mpr
  exact LinearMap.ext (fun x => rfl)

/-- Every actual map into the pair complex is reconstructed from its
first components. Its chain-map equation determines all second components. -/
theorem injectivePairComplexLift_reconstruct (V X : CochainComplex (ModuleCat.{uM} R) ℕ)
    (g : X ⟶ injectivePairComplex V) :
    injectivePairComplexLift V X (fun n => g.f n ≫ injectivePairComplexFirst V n) = g := by
  ext n
  apply ModuleCat.hom_ext_iff.mpr
  refine LinearMap.ext (fun x => ?_)
  apply Prod.ext rfl
  have h := ConcreteCategory.congr_hom (g.comm n (n + 1)) x
  simp only [injectivePairComplex, CochainComplex.of_d] at h
  have hf := congrArg Prod.fst h
  exact hf.symm

/-- The native universal property used by the pair complex: actual
chain maps into it are determined by their first components. -/
theorem injectivePairComplex_hom_ext (V X : CochainComplex (ModuleCat.{uM} R) ℕ)
    {g h : X ⟶ injectivePairComplex V}
    (heq : ∀ n, g.f n ≫ injectivePairComplexFirst V n =
      h.f n ≫ injectivePairComplexFirst V n) : g = h := by
  rw [← injectivePairComplexLift_reconstruct V X g,
    ← injectivePairComplexLift_reconstruct V X h]
  congr 1
  funext n
  exact heq n

/-- The pair construction is an actual functor. Its map is earned from
the first components through the same universal property. -/
def injectivePairFunctor : CochainComplex (ModuleCat.{uM} R) ℕ ⥤
    CochainComplex (ModuleCat.{uM} R) ℕ where
  obj := injectivePairComplex
  map {V W} f := injectivePairComplexLift W (injectivePairComplex V)
    (fun n => injectivePairComplexFirst V n ≫ f.f n)
  map_id V := by
    apply injectivePairComplex_hom_ext V (injectivePairComplex V)
    intro n
    simp only [injectivePairComplexLift_first, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp]
  map_comp {V W U} f g := by
    apply injectivePairComplex_hom_ext U (injectivePairComplex V)
    intro n
    simp only [HomologicalComplex.comp_f, Category.assoc,
      injectivePairComplexLift_first, injectivePairComplexLift_first_assoc]

/-- The actual functor map retains the original component map after
the first projection in every degree. -/
@[reassoc]
theorem injectivePairFunctor_map_first
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) (n : ℕ) :
    ((injectivePairFunctor (R := R)).map f).f n ≫ injectivePairComplexFirst W n =
      injectivePairComplexFirst V n ≫ f.f n :=
  injectivePairComplexLift_first W (injectivePairComplex V) _ n

/-- Both components of the actual functor map are the original module
maps, with no coefficient or universe transport. -/
theorem injectivePairFunctor_map_f_apply
    {V W : CochainComplex (ModuleCat.{uM} R) ℕ} (f : V ⟶ W) (n : ℕ)
    (x : (injectivePairComplex V).X n) :
    ((injectivePairFunctor (R := R)).map f).f n x =
      (f.f n x.1, f.f (n + 1) x.2) := by
  change (f.f n x.1,
      f.f (n + 1) (((injectivePairComplex V).d n (n + 1) x).1)) = _
  simp only [injectivePairComplex, CochainComplex.of_d]
  rfl

/-- The pair functor is additive by its native first-component
universal property. -/
instance injectivePairFunctor_additive : (injectivePairFunctor (R := R)).Additive where
  map_add := by
    intro V W f g
    apply injectivePairComplex_hom_ext W (injectivePairComplex V)
    intro n
    rw [HomologicalComplex.add_f_apply, Preadditive.add_comp, injectivePairFunctor_map_first,
      injectivePairFunctor_map_first, injectivePairFunctor_map_first,
      HomologicalComplex.add_f_apply, Preadditive.comp_add]

/-- The actual pair functor preserves every short exact sequence.
Exactness, monicity and epicity are proved on the two original degree
components, and then transferred by the native complex criterion. -/
theorem injectivePairFunctor_map_shortExact
    (S : ShortComplex (CochainComplex (ModuleCat.{uM} R) ℕ)) (hS : S.ShortExact) :
    (S.map (injectivePairFunctor (R := R))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (S.map (injectivePairFunctor (R := R))).map
    (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) n)
  let T₀ := S.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) n)
  let T₁ := S.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) (n + 1))
  have h₀ : T₀.ShortExact := hS.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) n)
  have h₁ : T₁.ShortExact := hS.map (HomologicalComplex.eval (ModuleCat.{uM} R) (.up ℕ) (n + 1))
  change T.ShortExact
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff T).mpr
    intro x hx
    change ((injectivePairFunctor (R := R)).map S.g).f n x = 0 at hx
    rw [injectivePairFunctor_map_f_apply] at hx
    have hx₀ : T₀.g x.1 = 0 := congrArg Prod.fst hx
    have hx₁ : T₁.g x.2 = 0 := congrArg Prod.snd hx
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff T₀).mp h₀.exact x.1 hx₀
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T₁).mp h₁.exact x.2 hx₁
    refine ⟨(a, b), ?_⟩
    change ((injectivePairFunctor (R := R)).map S.f).f n (a, b) = x
    rw [injectivePairFunctor_map_f_apply]
    exact Prod.ext ha hb
  · apply (ModuleCat.mono_iff_injective T.f).mpr
    intro x y hxy
    change ((injectivePairFunctor (R := R)).map S.f).f n x =
      ((injectivePairFunctor (R := R)).map S.f).f n y at hxy
    rw [injectivePairFunctor_map_f_apply, injectivePairFunctor_map_f_apply] at hxy
    exact Prod.ext
      (((ModuleCat.mono_iff_injective T₀.f).mp h₀.mono_f) (congrArg Prod.fst hxy))
      (((ModuleCat.mono_iff_injective T₁.f).mp h₁.mono_f) (congrArg Prod.snd hxy))
  · apply (ModuleCat.epi_iff_surjective T.g).mpr
    intro x
    obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective T₀.g).mp h₀.epi_g x.1
    obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective T₁.g).mp h₁.epi_g x.2
    refine ⟨(a, b), ?_⟩
    change ((injectivePairFunctor (R := R)).map S.g).f n (a, b) = x
    rw [injectivePairFunctor_map_f_apply]
    exact Prod.ext ha hb

/-- The exact pair functor preserves native homology, earned from the
preceding actual short exact sequence proof. -/
instance injectivePairFunctor_preservesHomology :
    Functor.PreservesHomology (injectivePairFunctor (R := R)) :=
  ((Functor.exact_tfae (injectivePairFunctor (R := R))).out 1 3).mp
    (fun S hS => injectivePairFunctor_map_shortExact S hS)

/-- Native finite-limit preservation of the same exact pair functor. -/
instance injectivePairFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (injectivePairFunctor (R := R)) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- Native finite-colimit preservation of the same exact pair functor. -/
instance injectivePairFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (injectivePairFunctor (R := R)) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Componentwise injectivity earns injectivity of the actual pair
complex. The extension is constructed using the native component factors. -/
theorem injectivePairComplex_injective (V : CochainComplex (ModuleCat.{uM} R) ℕ)
    (hV : ∀ n, Injective (V.X n)) : Injective (injectivePairComplex V) := by
  constructor
  intro X Y g f hf
  letI : Mono f := hf
  let a (n : ℕ) : Y.X n ⟶ V.X n := by
    letI := hV n
    exact Injective.factorThru (g.f n ≫ injectivePairComplexFirst V n) (f.f n)
  have ha (n : ℕ) : f.f n ≫ a n = g.f n ≫ injectivePairComplexFirst V n := by
    letI := hV n
    exact Injective.comp_factorThru _ _
  refine ⟨injectivePairComplexLift V Y a, ?_⟩
  apply injectivePairComplex_hom_ext V X
  intro n
  rw [HomologicalComplex.comp_f, Category.assoc, injectivePairComplexLift_first, ha]

/-- The graph of the original differential is an actual chain map into
the pair complex. -/
def injectivePairComplexInclusion (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    V ⟶ injectivePairComplex V :=
  injectivePairComplexLift V V (fun n => 𝟙 (V.X n))

/-- Its first degreewise projection is the original identity. -/
@[reassoc]
theorem injectivePairComplexInclusion_first (V : CochainComplex (ModuleCat.{uM} R) ℕ)
    (n : ℕ) :
    (injectivePairComplexInclusion V).f n ≫ injectivePairComplexFirst V n = 𝟙 (V.X n) :=
  injectivePairComplexLift_first V V (fun n => 𝟙 (V.X n)) n

/-- The original graph inclusions form a genuine natural
transformation into the exact pair functor. -/
def injectivePairFunctorUnit : 𝟭 (CochainComplex (ModuleCat.{uM} R) ℕ) ⟶
    injectivePairFunctor where
  app := injectivePairComplexInclusion
  naturality {V W} f := by
    apply injectivePairComplex_hom_ext W V
    intro n
    simp only [HomologicalComplex.comp_f, Category.assoc,
      injectivePairFunctor_map_first, injectivePairFunctor_map_first_assoc,
      injectivePairComplexInclusion_first_assoc,
      injectivePairComplexInclusion_first, Category.id_comp, Category.comp_id]

/-- The graph inclusion is monic in the actual cochain-complex category. -/
theorem injectivePairComplexInclusion_mono (V : CochainComplex (ModuleCat.{uM} R) ℕ) :
    Mono (injectivePairComplexInclusion V) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact mono_of_mono_fac (injectivePairComplexInclusion_first V n)

/-- Native injective presentations of the individual modules give an
actual injective presentation of every nonnegative cochain complex.
The component embeddings are assembled by the pair-complex universal
property; no compatible family of injective presentations is assumed. -/
theorem cochainNat_enoughInjectives [EnoughInjectives (ModuleCat.{uM} R)] :
    EnoughInjectives (CochainComplex (ModuleCat.{uM} R) ℕ) := by
  constructor
  intro V
  let p (n : ℕ) : InjectivePresentation (V.X n) :=
    Classical.choice (EnoughInjectives.presentation (V.X n))
  let J : CochainComplex (ModuleCat.{uM} R) ℕ :=
    CochainComplex.of (fun n => (p n).J) (fun _ => 0) (fun _ => zero_comp _)
  let f : V ⟶ injectivePairComplex J :=
    injectivePairComplexLift J V (fun n => (p n).f)
  have hJ : Injective (injectivePairComplex J) :=
    injectivePairComplex_injective J (fun n => (p n).injective)
  have hf : Mono f := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    letI := (p n).mono
    exact mono_of_mono_fac
      (injectivePairComplexLift_first J V (fun n => (p n).f) n)
  exact ⟨{ J := injectivePairComplex J, injective := hJ, f := f, mono := hf }⟩

section Field

variable {k : Type uR} [Field k]

/-- Injectivity of a vector space is earned directly from native Baer's
criterion: each field ideal is bottom or top, and both extensions are
constructed. The carrier and field universes stay independent. -/
theorem moduleCat_injective_over_field (V : ModuleCat.{uM} k) : Injective V := by
  letI : Module.Injective k V := Module.Baer.injective (by
    intro I g
    rcases Ideal.eq_bot_or_top I with rfl | rfl
    · refine ⟨0, ?_⟩
      intro x hx
      have hx₀ : x = 0 := by simpa using hx
      subst x
      change (0 : V) = g 0
      exact g.map_zero.symm
    · let f : k →ₗ[k] V :=
        { toFun := fun x => g ⟨x, by simp⟩
          map_add' := fun x y => g.map_add ⟨x, by simp⟩ ⟨y, by simp⟩
          map_smul' := fun a x => g.map_smul a ⟨x, by simp⟩ }
      exact ⟨f, fun _ _ => rfl⟩)
  exact Module.injective_object_of_injective_module k V

/-- Over a field, the same explicit pair complex is injective for every
input complex, using the preceding earned component injectivity theorem. -/
theorem injectivePairComplex_injective_over_field
    (V : CochainComplex (ModuleCat.{uM} k) ℕ) : Injective (injectivePairComplex V) :=
  injectivePairComplex_injective V (fun n => moduleCat_injective_over_field (V.X n))

end Field

end CochainComplex
