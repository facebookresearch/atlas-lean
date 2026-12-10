/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Lean.Elab.Tactic.Omega

/-!
# Split transitions of an injective inverse tower

A finite-prefix diagram represents evaluation at its last index. Its
inclusion into the next prefix is monic. Extending the evaluation map
through that inclusion gives a section of the original transition of an
injective inverse tower. The existing finite-recursive difference section
therefore makes its original product difference epimorphic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.InverseTower

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

def prefixObj (n : ℕ) (V : C) (m : ℕ) : C := if m ≤ n then V else 0

def prefixIso (n : ℕ) (V : C) (m : ℕ) (h : m ≤ n) : prefixObj n V m ≅ V :=
  eqToIso (by simp only [prefixObj, if_pos h])

theorem prefixObj_isZero (n : ℕ) (V : C) (m : ℕ) (h : ¬m ≤ n) :
    IsZero (prefixObj n V m) := by
  rw [prefixObj, if_neg h]
  exact isZero_zero C

def prefixTransition (n : ℕ) (V : C) (m : ℕ) : prefixObj n V (m + 1) ⟶ prefixObj n V m :=
  if h : m + 1 ≤ n then
    (prefixIso n V (m + 1) h).hom ≫ (prefixIso n V m (by omega)).inv
  else 0

def prefix (n : ℕ) (V : C) : ℕᵒᵖ ⥤ C := Functor.ofOpSequence (prefixTransition n V)

def fromPrefix (A : ℕᵒᵖ ⥤ C) (n : ℕ) {V : C} (a : V ⟶ A.obj (op n)) : prefix n V ⟶ A :=
  NatTrans.ofOpSequence
    (fun m => if h : m ≤ n then
      (prefixIso n V m h).hom ≫ a ≫ A.map (homOfLE h).op else 0) (by
      intro m
      by_cases h : m + 1 ≤ n
      · have hm : m ≤ n := by omega
        simp only [prefix, Functor.ofOpSequence_map_homOfLE_succ,
          prefixTransition, dif_pos h, dif_pos hm, Category.assoc,
          Iso.inv_hom_id_assoc]
        rw [← Functor.map_comp]
        congr 2
        exact Subsingleton.elim _ _
      · exact (prefixObj_isZero n V (m + 1) h).eq_of_src _ _)

def extension (n : ℕ) (V : C) : prefix n V ⟶ prefix (n + 1) V :=
  NatTrans.ofOpSequence
    (fun m => if h : m ≤ n then
      (prefixIso n V m h).hom ≫ (prefixIso (n + 1) V m (by omega)).inv else 0) (by
      intro m
      by_cases h : m + 1 ≤ n
      · have hm : m ≤ n := by omega
        have h' : m + 1 ≤ n + 1 := by omega
        simp only [prefix, Functor.ofOpSequence_map_homOfLE_succ,
          prefixTransition, dif_pos h, dif_pos hm, dif_pos h', Category.assoc,
          Iso.inv_hom_id_assoc]
      · exact (prefixObj_isZero n V (m + 1) h).eq_of_src _ _)

instance extension_mono (n : ℕ) (V : C) : Mono (extension n V) := by
  apply NatTrans.mono_of_mono_app
  intro m
  by_cases h : m.unop ≤ n
  · change Mono (if hm : m.unop ≤ n then
      (prefixIso n V m.unop hm).hom ≫ (prefixIso (n + 1) V m.unop (by omega)).inv else 0)
    rw [dif_pos h]
    infer_instance
  · have hz := prefixObj_isZero n V m.unop h
    constructor
    intro Z a b hab
    exact hz.eq_of_tgt a b

/-- The section is obtained by actual injectivity in the diagram category;
no section or epimorphism of the transition is an input. -/
def injectiveSplitTransition (I : ℕᵒᵖ ⥤ C) (hI : Injective I) (n : ℕ) :
    SplitEpi (I.map (homOfLE (Nat.le_succ n)).op) := by
  let V := I.obj (op n)
  let j := extension n V
  let a := fromPrefix I n (𝟙 V)
  obtain ⟨b, hb⟩ := hI.factors a j
  refine {
    section_ := (prefixIso (n + 1) V (n + 1) le_rfl).inv ≫ b.app (op (n + 1))
    id := ?_ }
  calc
    (prefixIso (n + 1) V (n + 1) le_rfl).inv ≫ b.app (op (n + 1)) ≫
        I.map (homOfLE (Nat.le_succ n)).op =
      (prefixIso (n + 1) V (n + 1) le_rfl).inv ≫
        (prefix (n + 1) V).map (homOfLE (Nat.le_succ n)).op ≫ b.app (op n) := by
          rw [← b.naturality]
    _ = (prefixIso n V n le_rfl).inv ≫ (j ≫ b).app (op n) := by
      simp [j, extension, prefix, prefixTransition, Category.assoc]
    _ = (prefixIso n V n le_rfl).inv ≫ a.app (op n) := by rw [hb]
    _ = 𝟙 V := by simp [a, fromPrefix, Category.assoc]

/-- The actual standard difference of an injective inverse tower is epi. -/
theorem injective_difference_epi [HasCountableProducts C]
    (I : ℕᵒᵖ ⥤ C) (hI : Injective I) : Epi (sequentialDifference I) :=
  epi_sequentialDifference_of_sections I
    (fun n => (injectiveSplitTransition I hI n).section_)
    (fun n => (injectiveSplitTransition I hI n).id)

section EnoughInjectives

variable [HasCountableProducts C] [EnoughInjectives C]

local instance : HasCountableProducts (ℕᵒᵖ ⥤ C) where
  out _ := inferInstance

def cofreeTerm (A : ℕᵒᵖ ⥤ C) (n : ℕ) : ℕᵒᵖ ⥤ C :=
  (evaluationRightAdjoint C (op n)).obj (Injective.under (A.obj (op n)))

theorem cofreeTerm_injective (A : ℕᵒᵖ ⥤ C) (n : ℕ) : Injective (cofreeTerm A n) := by
  letI : ((evaluation ℕᵒᵖ C).obj (op n)).PreservesMonomorphisms := inferInstance
  exact (evaluationAdjunctionLeft C (op n)).map_injective _ inferInstance

def cofreeComponent (A : ℕᵒᵖ ⥤ C) (n : ℕ) : A ⟶ cofreeTerm A n :=
  (evaluationAdjunctionLeft C (op n)).homEquiv _ _ (Injective.ι (A.obj (op n)))

@[reassoc]
theorem cofreeComponent_evaluation (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (cofreeComponent A n).app (op n) ≫
        Pi.π (fun _ : (op n : ℕᵒᵖ) ⟶ op n => Injective.under (A.obj (op n))) (𝟙 _) =
      Injective.ι (A.obj (op n)) := by
  simp [cofreeComponent, evaluationAdjunctionLeft]

def cofreeProduct (A : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ C := ∏ᶜ (cofreeTerm A)

def cofreeEmbedding (A : ℕᵒᵖ ⥤ C) : A ⟶ cofreeProduct A := Pi.lift (cofreeComponent A)

theorem cofreeProduct_injective (A : ℕᵒᵖ ⥤ C) : Injective (cofreeProduct A) where
  factors g f hf := by
    choose h hh using fun n => (cofreeTerm_injective A n).factors (g ≫ Pi.π (cofreeTerm A) n) f
    refine ⟨Pi.lift h, ?_⟩
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, Pi.lift_comp_π]
    exact hh n

theorem cofreeEmbedding_mono (A : ℕᵒᵖ ⥤ C) : Mono (cofreeEmbedding A) where
  right_cancellation {T} a b h := by
    ext n
    apply (cancel_mono (Injective.ι (A.obj n))).mp
    have hh := congrArg (fun f => (f ≫ Pi.π (cofreeTerm A) n.unop).app n ≫
      Pi.π (fun _ : n ⟶ n => Injective.under (A.obj n)) (𝟙 _)) h
    simpa only [cofreeEmbedding, Category.assoc, Pi.lift_comp_π, NatTrans.comp_app,
      cofreeComponent_evaluation] using hh

/-- Enough injectives of the coefficient category give actual injective
presentations of inverse towers through the native evaluation adjunction. -/
instance enoughInjectives_inverseTower : EnoughInjectives (ℕᵒᵖ ⥤ C) where
  presentation A := ⟨{
    J := cofreeProduct A
    injective := cofreeProduct_injective A
    f := cofreeEmbedding A
    mono := cofreeEmbedding_mono A }⟩

end EnoughInjectives

end CategoryTheory.InverseTower
