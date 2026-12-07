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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.IntegerFunctor

/-!
# Generator trivializations descend coherently to integers

The inverse generator trivialization retains both prescribed caps. Every
elementary cancellation and every chronological cap path preserves the signed
word trivialization. Consequently the integer multiplication equation follows
from the same constructed cap paths. It is not a fixed-point law supplied as
an additional premise.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory Reduction IdentityLoop.UnitNormalization

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

/-- Both orientations of the generator trivialization preserve their prescribed caps. -/
theorem signedLetterTrivialization_cap (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (s : Bool) :
    compositeTrivialization (signedLetterTrivialization e T s)
        (signedLetterTrivialization e T (!s)) = signedCap e s := by
  cases s
  · exact inverseTrivialization_inverse_cap e T
  · exact inverseTrivialization_forward_cap e T

/-- Cancelling the first opposite pair preserves the complete chronological trivialization. -/
theorem signedWordTrivialization_head_cancel (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    (s : Bool) (xs : List Bool) :
    signedWordTrivialization e T (s :: (!s) :: xs) =
      cancelTail (signedCap e s) (loopWordValue e xs) ≪≫ signedWordTrivialization e T xs := by
  change compositeTrivialization (signedLetterTrivialization e T s)
      (compositeTrivialization (signedLetterTrivialization e T (!s))
        (signedWordTrivialization e T xs)) = _
  rw [compositeTrivialization_nested, signedLetterTrivialization_cap]
  simp only [cancelTail, Iso.trans_assoc]

/-- Every positioned elementary cap cancellation preserves the full word trivialization. -/
theorem signedWordTrivialization_step (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    {xs ys : List Bool} (t : CancelStep xs ys) :
    signedWordTrivialization e T xs = cancelStepIso e t ≪≫ signedWordTrivialization e T ys := by
  induction t with
  | head s xs => exact signedWordTrivialization_head_cancel e T s xs
  | @cons s xs ys t ih =>
    change compositeTrivialization (signedLetterTrivialization e T s)
        (signedWordTrivialization e T xs) =
      whiskerLeftIso (signedLetter e s) (cancelStepIso e t) ≪≫
        compositeTrivialization (signedLetterTrivialization e T s) (signedWordTrivialization e T ys)
    rw [ih]
    apply Iso.ext
    simp only [compositeTrivialization_hom, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerLeft_comp, Category.assoc]

/-- Every whole cap reduction path preserves the same word trivialization. -/
theorem signedWordTrivialization_path (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    {xs ys : List Bool} (p : CancelPath xs ys) :
    signedWordTrivialization e T xs = cancelPathIso e p ≪≫ signedWordTrivialization e T ys := by
  induction p with
  | refl xs => simp [cancelPathIso]
  | cons t p ih =>
    rw [signedWordTrivialization_step e T t, ih]
    simp only [cancelPathIso, Iso.trans_assoc]

/-- Normalization retains the full constructed trivialization, including both cap routes. -/
theorem signedWordTrivialization_normalize (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (xs : List Bool) :
    signedWordTrivialization e T xs =
      normalizeWord e xs ≪≫ signedWordTrivialization e T (reduceWord xs) := by
  simpa only [cancelPathIso_normalizePath] using
    signedWordTrivialization_path e T (CancelPath.normalizePath xs)

/-- The literal integer-word trivialization through its canonical representative. -/
def integerWordTrivialization (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (n : ℤ) :
    integerWordValue e n ≅ 𝟙 a := signedWordTrivialization e T (integerWord n)

/-- The entire integer-word multiplication equation follows from cap-path compatibility. -/
theorem integerWordTrivialization_composition (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (m n : ℤ) :
    integerWordComposition e m n ≪≫ integerWordTrivialization e T (m + n) =
      compositeTrivialization (integerWordTrivialization e T m) (integerWordTrivialization e T n) := by
  calc
    _ = wordComposition (signedLetter e) (integerWord m) (integerWord n) ≪≫
          signedWordTrivialization e T (integerWord m ++ integerWord n) := by
      let merge := wordComposition (signedLetter e) (integerWord m) (integerWord n)
      let path := cancelPathIso e (CancelPath.integerPath m n)
      let final := signedWordTrivialization e T (integerWord (m + n))
      change (merge ≪≫ path) ≪≫ final =
        merge ≪≫ signedWordTrivialization e T (integerWord m ++ integerWord n)
      exact (Iso.trans_assoc merge path final).trans
        (congrArg (fun i => merge ≪≫ i)
          (signedWordTrivialization_path e T (CancelPath.integerPath m n)).symm)
    _ = _ := signedWordTrivialization_composition e T (integerWord m) (integerWord n)

variable {f f' g g' : a ⟶ a}

/-- Composition of trivializations is natural under the two actual source isomorphisms. -/
theorem compositeTrivialization_precompose (i : f ≅ f') (j : g ≅ g')
    (L : f' ≅ 𝟙 a) (M : g' ≅ 𝟙 a) :
    (whiskerRightIso i g ≪≫ whiskerLeftIso f' j) ≪≫ compositeTrivialization L M =
      compositeTrivialization (i ≪≫ L) (j ≪≫ M) := by
  apply Iso.ext
  change (i.hom ▷ g ≫ f' ◁ j.hom) ≫
      f' ◁ M.hom ≫ (ρ_ f').hom ≫ L.hom =
    f ◁ (j.hom ≫ M.hom) ≫ (ρ_ f).hom ≫ i.hom ≫ L.hom
  calc
    _ = (i.hom ▷ g ≫ f' ◁ (j.hom ≫ M.hom)) ≫ (ρ_ f').hom ≫ L.hom := by
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = (f ◁ (j.hom ≫ M.hom) ≫ i.hom ▷ 𝟙 a) ≫ (ρ_ f').hom ≫ L.hom :=
      congrArg (fun k => k ≫ (ρ_ f').hom ≫ L.hom)
        (Bicategory.whisker_exchange i.hom (j.hom ≫ M.hom)).symm
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun k => f ◁ (j.hom ≫ M.hom) ≫ k)
          (Bicategory.rightUnitor_naturality_assoc i.hom L.hom)

/-- The integer trivialization retains the original inverse identity-tail comparison. -/
def integerTrivialization (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (n : ℤ) : integerValue e n ≅ 𝟙 a :=
  (wordTailIso e (integerWord n)).symm ≪≫ integerWordTrivialization e T n

private def integerTrivializationNativeTail (e : a ≌ a) (n : ℤ) :
    @Iso (a ⟶ a) (homCategory a a) (integerWordValue e n) (integerValue e n) := by
  with_unfolding_all exact wordTailIso e (integerWord n)

/-- The actual integer multiplication preserves the full derived trivialization. -/
theorem integerTrivialization_composition (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (m n : ℤ) :
    integerComposition e m n ≪≫ integerTrivialization e T (m + n) =
      compositeTrivialization (integerTrivialization e T m) (integerTrivialization e T n) := by
  let restoreM := (integerTrivializationNativeTail e m).symm
  let restoreN := (integerTrivializationNativeTail e n).symm
  let first := whiskerRightIso restoreM (integerValue e n)
  let second := whiskerLeftIso (integerWordValue e m) restoreN
  let restore := first ≪≫ second
  let merge := integerWordComposition e m n
  let tail := integerTrivializationNativeTail e (m + n)
  let final := integerWordTrivialization e T (m + n)
  calc
    _ = restore ≪≫ merge ≪≫ final := by
      apply Iso.ext
      with_unfolding_all
        change (first.hom ≫ second.hom ≫ merge.hom ≫ tail.hom) ≫ tail.inv ≫ final.hom =
          (first.hom ≫ second.hom) ≫ merge.hom ≫ final.hom
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = restore ≪≫
        compositeTrivialization (integerWordTrivialization e T m) (integerWordTrivialization e T n) := by
      with_unfolding_all
        exact congrArg (fun i => restore ≪≫ i) (integerWordTrivialization_composition e T m n)
    _ = _ := by
      have h := compositeTrivialization_precompose restoreM restoreN
        (integerWordTrivialization e T m) (integerWordTrivialization e T n)
      with_unfolding_all exact h

/-- Equality transport of the integer value retains the entire derived trivialization. -/
theorem integerTrivialization_transport (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    {m n : ℤ} (h : m = n) :
    (eqToIso (congrArg (integerValue e) h)).symm ≪≫ integerTrivialization e T m =
      integerTrivialization e T n := by
  subst n
  simp

private theorem signedWordTrivialization_eqToIso (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    {xs ys : List Bool} (h : xs = ys) :
    signedWordTrivialization e T xs =
      eqToIso (congrArg (loopWordValue e) h) ≪≫ signedWordTrivialization e T ys := by
  subst ys
  exact (Iso.refl_trans _).symm

private theorem trimmedWordTrivialization_reindex (e : a ≌ a) (T : e.hom ≅ 𝟙 a)
    {xs ys : List Bool} (h : xs = ys) :
    (eqToIso (congrArg (trimWordValue e) h)).symm ≪≫
        ((wordTailIso e xs).symm ≪≫ signedWordTrivialization e T xs) =
      (wordTailIso e ys).symm ≪≫ signedWordTrivialization e T ys := by
  subst ys
  exact Iso.refl_trans _

private theorem trimmedWordTrivialization_singleton (e : a ≌ a) (T : e.hom ≅ 𝟙 a) (s : Bool) :
    (wordTailIso e [s]).symm ≪≫ signedWordTrivialization e T [s] = signedLetterTrivialization e T s := by
  let L := signedLetterTrivialization e T s
  with_unfolding_all
    change (ρ_ (signedLetter e s)).symm ≪≫ compositeTrivialization L (Iso.refl (𝟙 a)) = L
  rw [compositeTrivialization_right_unit]
  apply Iso.ext
  with_unfolding_all
    change (ρ_ (signedLetter e s)).inv ≫ (ρ_ (signedLetter e s)).hom ≫ L.hom = L.hom
    exact Iso.inv_hom_id_assoc (ρ_ (signedLetter e s)) L.hom

/-- The nullary trivialization is exactly the inverse of the original whole weak-unit comparison. -/
theorem integerTrivialization_zero (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    integerTrivialization e T 0 = (integerUnit e).symm := by
  let zeroCast : @Iso (a ⟶ a) (homCategory a a) (integerWordValue e 0) (𝟙 a) :=
    eqToIso (congrArg (loopWordValue e) integerWord_zero)
  let tail := integerTrivializationNativeTail e 0
  have hWord : integerWordTrivialization e T 0 = zeroCast := by
    exact (signedWordTrivialization_eqToIso e T integerWord_zero).trans (Iso.trans_refl zeroCast)
  let left := congrArg (fun i => tail.symm ≪≫ i) hWord
  let right := (Iso.trans_symm zeroCast.symm tail).trans
    (congrArg (fun i => tail.symm ≪≫ i) (Iso.symm_symm_eq zeroCast))
  with_unfolding_all exact left.trans right.symm

/-- The positive trivialization reads back to the input after the proved literal generator equality. -/
theorem integerTrivialization_one (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    (eqToIso (integerValue_one e)).symm ≪≫ integerTrivialization e T 1 = T := by
  let reindex := trimmedWordTrivialization_reindex e T integerWord_one
  let readback := trimmedWordTrivialization_singleton e T true
  with_unfolding_all exact reindex.trans readback

/-- The opposite generator uses the inverse trivialization constructed from the same prescribed caps. -/
theorem integerTrivialization_neg_one (e : a ≌ a) (T : e.hom ≅ 𝟙 a) :
    (eqToIso (integerValue_neg_one e)).symm ≪≫ integerTrivialization e T (-1) =
      inverseTrivialization e T := by
  let reindex := trimmedWordTrivialization_reindex e T integerWord_neg_one
  let readback := trimmedWordTrivialization_singleton e T false
  with_unfolding_all exact reindex.trans readback

end CategoryTheory.Bicategory.CoherentLoop
