/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Monoidal.Discrete
public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerComposition

/-!
# The complete local monoidal functor of integer loops

All multiplication and unit maps are constructed from one specified adjoint
equivalence. Their naturality, associativity and both unit equations are proved
before the native monoidal functor structure is assembled. Transport through
the original right unitors removes the displayed identity tails, so the two
integer generators retain the same forward and inverse one-morphisms.

This ordinary monoidal functor is the local input to the integer-source
pseudofunctor. It does not supply the Bicat action tensorator or its HTA laws.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory Reduction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- The standard integer source uses its additive group law through `Multiplicative`. -/
abbrev IntegerLetters := Discrete (Multiplicative ℤ)

/-- The literal word interpretation of the discrete integer source. -/
def integerWordFunctor (e : a ≌ a) : IntegerLetters ⥤ EndMonoidal a :=
  Discrete.functor fun n : Multiplicative ℤ => integerWordValue e n.toAdd

/-- A discrete source map is the integer equality transport of its two actual indices. -/
private theorem integerWordFunctor_map_of_toAdd_eq (e : a ≌ a) {X Y : IntegerLetters}
    (f : X ⟶ Y) (p : X.as.toAdd = Y.as.toAdd) :
    (integerWordFunctor e).map f = eqToHom (congrArg (integerWordValue e) p) := by
  rcases X with ⟨x⟩
  rcases Y with ⟨y⟩
  let xy : (Discrete.mk x : IntegerLetters) = Discrete.mk y :=
    congrArg (fun n : ℤ => Discrete.mk (Multiplicative.ofAdd n)) p
  have hf : f = eqToHom xy := Subsingleton.elim _ _
  have hm := congrArg (fun h => (integerWordFunctor e).map h) hf
  exact hm.trans (eqToHom_map (integerWordFunctor e) xy)

/-- The complete local monoidal structure is derived from the actual cap paths. -/
def integerWordFunctorCore (e : a ≌ a) : (integerWordFunctor e).CoreMonoidal where
  εIso := integerWordUnit e
  μIso X Y := integerWordComposition e X.as.toAdd Y.as.toAdd
  μIso_hom_natural_left := by
    rintro ⟨x⟩ ⟨y⟩ ⟨h⟩ ⟨z⟩
    cases h
    simp [integerWordFunctor, Discrete.functor]
  μIso_hom_natural_right := by
    rintro ⟨z⟩ ⟨x⟩ ⟨y⟩ ⟨h⟩
    cases h
    simp [integerWordFunctor, Discrete.functor]
  associativity X Y Z := by
    let m := X.as.toAdd
    let n := Y.as.toAdd
    let k := Z.as.toAdd
    rw [integerWordFunctor_map_of_toAdd_eq e (MonoidalCategoryStruct.associator X Y Z).hom (add_assoc m n k)]
    have h := congrArg Iso.hom (integerWordComposition_associativity e m n k)
    with_unfolding_all exact h
  left_unitality X := by
    let n := X.as.toAdd
    rw [integerWordFunctor_map_of_toAdd_eq e (MonoidalCategoryStruct.leftUnitor X).hom (zero_add n)]
    have h := congrArg Iso.hom (integerWordComposition_left_unit e n)
    with_unfolding_all exact h.symm
  right_unitality X := by
    let n := X.as.toAdd
    rw [integerWordFunctor_map_of_toAdd_eq e (MonoidalCategoryStruct.rightUnitor X).hom (add_zero n)]
    have h := congrArg Iso.hom (integerWordComposition_right_unit e n)
    with_unfolding_all exact h.symm

instance integerWordFunctorMonoidal (e : a ≌ a) : (integerWordFunctor e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (integerWordFunctorCore e)

/-- Read back the same actual whole multiplication isomorphism from the assembled functor. -/
theorem integerWordFunctor_muIso (e : a ≌ a) (X Y : IntegerLetters) :
    Functor.Monoidal.μIso (integerWordFunctor e) X Y =
      integerWordComposition e X.as.toAdd Y.as.toAdd := by
  apply Iso.ext
  rfl

/-- Read back the same actual nullary isomorphism from the assembled functor. -/
theorem integerWordFunctor_epsilonIso (e : a ≌ a) :
    Functor.Monoidal.εIso (integerWordFunctor e) = integerWordUnit e := by
  apply Iso.ext
  rfl

/-- Evaluate a nonempty word without its displayed trailing identity one-morphism. -/
def trimWordValue (e : a ≌ a) : List Bool → (a ⟶ a)
  | [] => 𝟙 a
  | [s] => signedLetter e s
  | s :: t :: xs => signedLetter e s ≫ trimWordValue e (t :: xs)

/-- Remove only the displayed identity tail through the original right unitors. -/
def wordTailIso (e : a ≌ a) : (xs : List Bool) → loopWordValue e xs ≅ trimWordValue e xs
  | [] => Iso.refl _
  | [s] => ρ_ (signedLetter e s)
  | s :: t :: xs => whiskerLeftIso (signedLetter e s) (wordTailIso e (t :: xs))

/-- Integer powers retaining the literal forward and inverse generator one-morphisms. -/
def integerValue (e : a ≌ a) (n : ℤ) : a ⟶ a := trimWordValue e (integerWord n)

@[simp] theorem integerValue_zero (e : a ≌ a) : integerValue e 0 = 𝟙 a := by
  simp only [integerValue, integerWord_zero, trimWordValue]

@[simp] theorem integerValue_one (e : a ≌ a) : integerValue e 1 = e.hom := by
  simp only [integerValue, integerWord_one, trimWordValue, signedLetter]

@[simp] theorem integerValue_neg_one (e : a ≌ a) : integerValue e (-1) = e.inv := by
  simp only [integerValue, integerWord_neg_one, trimWordValue, signedLetter]

/-- The same integer interpretation, with its original identity tails removed. -/
def integerFunctor (e : a ≌ a) : IntegerLetters ⥤ EndMonoidal a :=
  Discrete.functor fun n : Multiplicative ℤ => integerValue e n.toAdd

/-- The whole original-unit comparison between the two integer interpretations. -/
def integerTailIso (e : a ≌ a) : integerWordFunctor e ≅ integerFunctor e :=
  NatIso.ofComponents (fun X => wordTailIso e (integerWord X.as.toAdd)) (by
    rintro ⟨x⟩ ⟨y⟩ ⟨h⟩
    cases h
    simp [integerWordFunctor, integerFunctor, Discrete.functor])

instance integerFunctorMonoidal (e : a ≌ a) : (integerFunctor e).Monoidal :=
  Functor.Monoidal.transport (integerTailIso e)

/-- The actual integer composition retains both original identity-tail comparisons. -/
def integerComposition (e : a ≌ a) (m n : ℤ) :
    integerValue e m ≫ integerValue e n ≅ integerValue e (m + n) :=
  whiskerRightIso (wordTailIso e (integerWord m)).symm (integerValue e n) ≪≫
    whiskerLeftIso (integerWordValue e m) (wordTailIso e (integerWord n)).symm ≪≫
      integerWordComposition e m n ≪≫ wordTailIso e (integerWord (m + n))

/-- This is the same whole multiplication isomorphism of the transported monoidal functor. -/
theorem integerFunctor_muIso (e : a ≌ a) (X Y : IntegerLetters) :
    Functor.Monoidal.μIso (integerFunctor e) X Y = integerComposition e X.as.toAdd Y.as.toAdd := by
  apply Iso.ext
  change Functor.LaxMonoidal.μ (integerFunctor e) X Y = _
  rw [Functor.Monoidal.transport_μ (integerTailIso e) X Y,
    ← Functor.Monoidal.μIso_hom (integerWordFunctor e) X Y, integerWordFunctor_muIso e X Y,
    MonoidalCategory.tensorHom_def]
  let m := X.as.toAdd
  let n := Y.as.toAdd
  let first := (wordTailIso e (integerWord m)).inv ▷ integerValue e n
  let second := integerWordValue e m ◁ (wordTailIso e (integerWord n)).inv
  let last := (integerWordComposition e m n).hom ≫ (wordTailIso e (integerWord (m + n))).hom
  with_unfolding_all
    change (first ≫ second) ≫ last = first ≫ second ≫ last
    exact Category.assoc first second last

/-- The actual nullary comparison retains the same word-zero map and original tail unitor. -/
def integerUnit (e : a ≌ a) : 𝟙 a ≅ integerValue e 0 :=
  integerWordUnit e ≪≫ wordTailIso e (integerWord 0)

/-- The transported monoidal functor's entire nullary isomorphism is the same constructed map. -/
theorem integerFunctor_epsilonIso (e : a ≌ a) :
    Functor.Monoidal.εIso (integerFunctor e) = integerUnit e := by
  apply Iso.ext
  change Functor.LaxMonoidal.ε (integerFunctor e) = _
  with_unfolding_all
    rw [Functor.Monoidal.transport_ε (integerTailIso e),
      ← Functor.Monoidal.εIso_hom (integerWordFunctor e), integerWordFunctor_epsilonIso]
    let unitMap := (integerWordUnit e).hom ≫ (wordTailIso e (integerWord 0)).hom
    change unitMap = unitMap
    rfl

/-- The positive generator of the actual integer interpretation is the original forward loop. -/
theorem integerFunctor_generator (e : a ≌ a) :
    (integerFunctor e).obj ⟨Multiplicative.ofAdd 1⟩ = e.hom := integerValue_one e

/-- The negative generator is the same chosen inverse loop. -/
theorem integerFunctor_inverse_generator (e : a ≌ a) :
    (integerFunctor e).obj ⟨Multiplicative.ofAdd (-1)⟩ = e.inv := integerValue_neg_one e

/-- The trimmed comparison for specified words, with the original reduction transport. -/
private def trimmedWordPairIso (e : a ≌ a) (xs ys zs : List Bool) (p : reduceWord (xs ++ ys) = zs) :
    trimWordValue e xs ≫ trimWordValue e ys ≅ trimWordValue e zs :=
  whiskerRightIso (wordTailIso e xs).symm (trimWordValue e ys) ≪≫
    whiskerLeftIso (loopWordValue e xs) (wordTailIso e ys).symm ≪≫
      (wordComposition (signedLetter e) xs ys ≪≫ normalizeWord e (xs ++ ys) ≪≫
        eqToIso (congrArg (loopWordValue e) p)) ≪≫ wordTailIso e zs

private theorem integerComposition_eq_trimmedWordPairIso (e : a ≌ a) (m n : ℤ) :
    integerComposition e m n =
      trimmedWordPairIso e (integerWord m) (integerWord n) (integerWord (m + n))
        (reduceWord_integerWord_append m n) := by
  unfold integerComposition integerWordComposition integerWordValue integerValue trimmedWordPairIso
  rw [cancelPathIso_integerPath]

private theorem integerWordWhiskerLeftIso_refl (f g : a ⟶ a) :
    whiskerLeftIso f (Iso.refl g) = Iso.refl (f ≫ g) := by
  apply Iso.ext
  with_unfolding_all
    change f ◁ 𝟙 g = 𝟙 (f ≫ g)
    exact whiskerLeft_id f g

private theorem normalizeWord_singleton_refl (e : a ≌ a) (s : Bool) :
    normalizeWord e [s] = Iso.refl (loopWordValue e [s]) := by
  cases s
  · with_unfolding_all
      change whiskerLeftIso e.inv (Iso.refl (𝟙 a)) ≪≫
        Iso.refl (e.inv ≫ 𝟙 a) ≪≫ Iso.refl (e.inv ≫ 𝟙 a) = Iso.refl (e.inv ≫ 𝟙 a)
      simp only [integerWordWhiskerLeftIso_refl, Iso.refl_trans]
  · with_unfolding_all
      change whiskerLeftIso e.hom (Iso.refl (𝟙 a)) ≪≫
        Iso.refl (e.hom ≫ 𝟙 a) ≪≫ Iso.refl (e.hom ≫ 𝟙 a) = Iso.refl (e.hom ≫ 𝟙 a)
      simp only [integerWordWhiskerLeftIso_refl, Iso.refl_trans]

private theorem appendCancellationAfterIdentity (f g h : a ⟶ a)
    (E : g ≅ g) (cap : f ≫ g ≅ h) (hE : E = Iso.refl g) :
    (whiskerLeftIso f E ≪≫ cap ≪≫ Iso.refl h) ≪≫ Iso.refl h = cap := by
  subst E
  simp only [integerWordWhiskerLeftIso_refl, Iso.refl_trans, Iso.trans_refl]

/-- The actual chosen cancellation is the entire reduction of two opposite letters. -/
private theorem normalizeWord_opposite_pair (e : a ≌ a) (s : Bool)
    (p : reduceWord ([s] ++ [!s]) = []) :
    normalizeWord e ([s] ++ [!s]) ≪≫ eqToIso (congrArg (loopWordValue e) p) =
      cancelTail (signedCap e s) (𝟙 a) := by
  cases s
  · with_unfolding_all
      change (whiskerLeftIso e.inv (normalizeWord e [true]) ≪≫ cancelTail e.counit (𝟙 a) ≪≫
        Iso.refl (𝟙 a)) ≪≫ Iso.refl (𝟙 a) = cancelTail e.counit (𝟙 a)
      exact appendCancellationAfterIdentity e.inv (loopWordValue e [true]) (𝟙 a)
        (normalizeWord e [true]) (cancelTail e.counit (𝟙 a)) (normalizeWord_singleton_refl e true)
  · with_unfolding_all
      change (whiskerLeftIso e.hom (normalizeWord e [false]) ≪≫ cancelTail e.unit.symm (𝟙 a) ≪≫
        Iso.refl (𝟙 a)) ≪≫ Iso.refl (𝟙 a) = cancelTail e.unit.symm (𝟙 a)
      exact appendCancellationAfterIdentity e.hom (loopWordValue e [false]) (𝟙 a)
        (normalizeWord e [false]) (cancelTail e.unit.symm (𝟙 a)) (normalizeWord_singleton_refl e false)

/-- The restored right tails combine to the right unitor of the pair before applying its cap. -/
private theorem trimmedPair_tail_cancel (f g : a ⟶ a) (cap : f ≫ g ≅ 𝟙 a) :
    whiskerRightIso (ρ_ f).symm g ≪≫ whiskerLeftIso (f ≫ 𝟙 a) (ρ_ g).symm ≪≫
      ((α_ f (𝟙 a) (g ≫ 𝟙 a) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 a))) ≪≫
        cancelTail cap (𝟙 a)) = cap := by
  let restore : f ≫ g ≅ (f ≫ g) ≫ 𝟙 a :=
    whiskerRightIso (ρ_ f).symm g ≪≫ whiskerLeftIso (f ≫ 𝟙 a) (ρ_ g).symm ≪≫
      α_ f (𝟙 a) (g ≫ 𝟙 a) ≪≫ whiskerLeftIso f (λ_ (g ≫ 𝟙 a)) ≪≫ (α_ f g (𝟙 a)).symm
  let finish : (f ≫ g) ≫ 𝟙 a ≅ 𝟙 a :=
    whiskerRightIso cap (𝟙 a) ≪≫ λ_ (𝟙 a)
  have hRestore : restore = (ρ_ (f ≫ g)).symm := by
    apply Iso.ext
    simp only [restore, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    bicategory
  calc
    _ = restore ≪≫ finish := by simp only [restore, finish, cancelTail, Iso.trans_assoc]
    _ = (ρ_ (f ≫ g)).symm ≪≫ finish := by rw [hRestore]
    _ = cap := by
      apply Iso.ext
      simp only [finish, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, unitors_equal,
        rightUnitor_naturality, Iso.inv_hom_id_assoc]

private theorem trimmedWordPairIso_eq_cap (e : a ≌ a) (s : Bool)
    {xs ys zs : List Bool} (p : reduceWord (xs ++ ys) = zs)
    (hx : xs = [s]) (hy : ys = [!s]) (hz : zs = []) :
    HEq (trimmedWordPairIso e xs ys zs p) (signedCap e s) := by
  subst hx
  subst hy
  subst hz
  apply heq_of_eq
  unfold trimmedWordPairIso
  rw [normalizeWord_opposite_pair e s p, wordComposition_cons, wordComposition_left_unit]
  with_unfolding_all
    change
      whiskerRightIso (ρ_ (signedLetter e s)).symm (signedLetter e (!s)) ≪≫
        whiskerLeftIso (signedLetter e s ≫ 𝟙 a) (ρ_ (signedLetter e (!s))).symm ≪≫
        ((α_ (signedLetter e s) (𝟙 a) (signedLetter e (!s) ≫ 𝟙 a) ≪≫
          whiskerLeftIso (signedLetter e s) (λ_ (signedLetter e (!s) ≫ 𝟙 a))) ≪≫
          cancelTail (signedCap e s) (𝟙 a)) ≪≫ Iso.refl (𝟙 a) = signedCap e s
  rw [Iso.trans_refl]
  exact trimmedPair_tail_cancel (signedLetter e s) (signedLetter e (!s)) (signedCap e s)

/-- The positive-negative multiplication retains the original unit cap, including its inverse map. -/
theorem integerComposition_one_neg_one (e : a ≌ a) :
    HEq (integerComposition e 1 (-1)) e.unit.symm := by
  have hsum : (1 : ℤ) + (-1) = 0 := by decide
  let hzero := (congrArg integerWord hsum).trans integerWord_zero
  exact (heq_of_eq (integerComposition_eq_trimmedWordPairIso e 1 (-1))).trans
    (trimmedWordPairIso_eq_cap e true _ integerWord_one integerWord_neg_one hzero)

/-- The negative-positive multiplication retains the original counit cap, including its inverse map. -/
theorem integerComposition_neg_one_one (e : a ≌ a) :
    HEq (integerComposition e (-1) 1) e.counit := by
  have hsum : (-1 : ℤ) + 1 = 0 := by decide
  let hzero := (congrArg integerWord hsum).trans integerWord_zero
  exact (heq_of_eq (integerComposition_eq_trimmedWordPairIso e (-1) 1)).trans
    (trimmedWordPairIso_eq_cap e false _ integerWord_neg_one integerWord_one hzero)

#print axioms integerWordFunctorCore
#print axioms integerFunctor_muIso
#print axioms integerFunctor_epsilonIso
#print axioms integerComposition_one_neg_one
#print axioms integerComposition_neg_one_one

end CategoryTheory.Bicategory.CoherentLoop
