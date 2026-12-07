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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.TensorReduction

/-!
# Coherent integer composition from the original signed-word caps

An integer is represented by its standard reduced signed word. Multiplication
first uses the original word concatenation isomorphism, then the actual cap
reduction path. The complete associativity equation is proved by comparison of
the two chronological reduction paths. It is not an assumed power law.

This is the local integer-loop representation. The monoidal Bicat action and
its source-matched Serre generator remain additional construction obligations.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory Reduction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

namespace Reduction.CancelPath

/-- Retype the two endpoints of the same chronological reduction path. -/
def retype {xs xs' ys ys' : List Bool} (h : xs = xs') (k : ys = ys')
    (p : CancelPath xs ys) : CancelPath xs' ys' := by
  cases h
  cases k
  exact p

/-- The canonical reduction from two integer representatives to their sum. -/
def integerPath (m n : ℤ) : CancelPath (integerWord m ++ integerWord n) (integerWord (m + n)) :=
  retype rfl (reduceWord_integerWord_append m n) (normalizePath (integerWord m ++ integerWord n))

/-- The actual chronological path which multiplies the first two integers first. -/
def integerLeftPath (m n k : ℤ) :
    CancelPath ((integerWord m ++ integerWord n) ++ integerWord k) (integerWord ((m + n) + k)) :=
  ((integerPath m n).appendRight (integerWord k)).append (integerPath (m + n) k)

/-- The actual chronological path which multiplies the last two integers first. -/
def integerRightPath (m n k : ℤ) :
    CancelPath (integerWord m ++ (integerWord n ++ integerWord k)) (integerWord (m + (n + k))) :=
  ((integerPath n k).prependWord (integerWord m)).append (integerPath m (n + k))

end Reduction.CancelPath

/-- Endpoint retyping preserves the actual cap isomorphism, with both equality transports visible. -/
theorem cancelPathIso_retype (e : a ≌ a) {xs xs' ys ys' : List Bool}
    (h : xs = xs') (k : ys = ys') (p : CancelPath xs ys) :
    cancelPathIso e (p.retype h k) = eqToIso (congrArg (loopWordValue e) h.symm) ≪≫
      cancelPathIso e p ≪≫ eqToIso (congrArg (loopWordValue e) k) := by
  cases h
  cases k
  simp [CancelPath.retype]

/-- The canonical integer path is exactly the same normalization map and endpoint transport. -/
theorem cancelPathIso_integerPath (e : a ≌ a) (m n : ℤ) :
    cancelPathIso e (CancelPath.integerPath m n) =
      normalizeWord e (integerWord m ++ integerWord n) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_integerWord_append m n)) := by
  simp only [CancelPath.integerPath, cancelPathIso_retype, cancelPathIso_normalizePath,
    eqToIso_refl, Iso.refl_trans]

/-- The two complete integer reduction paths agree, retaining their source and target transports. -/
theorem integerPath_associativity (e : a ≌ a) (m n k : ℤ) :
    cancelPathIso e (CancelPath.integerLeftPath m n k) ≪≫
        eqToIso (congrArg (fun z => loopWordValue e (integerWord z)) (add_assoc m n k)) =
      eqToIso (congrArg (loopWordValue e)
        (List.append_assoc (integerWord m) (integerWord n) (integerWord k))) ≪≫
          cancelPathIso e (CancelPath.integerRightPath m n k) := by
  let h := List.append_assoc (integerWord m) (integerWord n) (integerWord k)
  let q := eqToIso (congrArg (loopWordValue e) h)
  let r := eqToIso (congrArg (fun z => loopWordValue e (integerWord z)) (add_assoc m n k))
  have comparison := cancelPathIso_unique e
    ((CancelPath.integerLeftPath m n k).retype h (congrArg integerWord (add_assoc m n k)))
    (CancelPath.integerRightPath m n k)
  rw [cancelPathIso_retype] at comparison
  change q.symm ≪≫ cancelPathIso e (CancelPath.integerLeftPath m n k) ≪≫ r =
    cancelPathIso e (CancelPath.integerRightPath m n k) at comparison
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc] using
    congrArg Iso.hom (congrArg (fun i => q ≪≫ i) comparison)

/-- The literal word value at an integer normal form. -/
def integerWordValue (e : a ≌ a) (n : ℤ) : a ⟶ a := loopWordValue e (integerWord n)

/-- Integer multiplication through the original concatenation and actual cap reduction. -/
def integerWordComposition (e : a ≌ a) (m n : ℤ) :
    integerWordValue e m ≫ integerWordValue e n ≅ integerWordValue e (m + n) :=
  wordComposition (signedLetter e) (integerWord m) (integerWord n) ≪≫
    cancelPathIso e (CancelPath.integerPath m n)

/-- The complete three-integer equation retains the original bicategory associator. -/
theorem integerWordComposition_associativity (e : a ≌ a) (m n k : ℤ) :
    whiskerRightIso (integerWordComposition e m n) (integerWordValue e k) ≪≫
        integerWordComposition e (m + n) k ≪≫
          eqToIso (congrArg (integerWordValue e) (add_assoc m n k)) =
      α_ (integerWordValue e m) (integerWordValue e n) (integerWordValue e k) ≪≫
        whiskerLeftIso (integerWordValue e m) (integerWordComposition e n k) ≪≫
          integerWordComposition e m (n + k) := by
  let L := loopWordValue e
  let W := integerWord
  let V (z : ℤ) : a ⟶ a := L (W z)
  let word (xs ys : List Bool) : L xs ≫ L ys ≅ L (xs ++ ys) := wordComposition (signedLetter e) xs ys
  let path (m n : ℤ) : L (W m ++ W n) ≅ V (m + n) := cancelPathIso e (CancelPath.integerPath m n)
  let assoc := α_ (V m) (V n) (V k)
  let firstLeft := whiskerRightIso (word (W m) (W n)) (V k)
  let mergeLeft := word (W m ++ W n) (W k)
  let leftWord := firstLeft ≪≫ mergeLeft
  let firstRight := whiskerLeftIso (V m) (word (W n) (W k))
  let mergeRight := word (W m) (W n ++ W k)
  let rightWord := assoc ≪≫ firstRight ≪≫ mergeRight
  let leftPath := cancelPathIso e (CancelPath.integerLeftPath m n k)
  let rightPath := cancelPathIso e (CancelPath.integerRightPath m n k)
  let inputCast := eqToIso (congrArg L (List.append_assoc (W m) (W n) (W k)))
  let outputCast : V ((m + n) + k) ≅ V (m + (n + k)) :=
    eqToIso (congrArg (integerWordValue e) (add_assoc m n k))
  have left : whiskerRightIso (word (W m) (W n) ≪≫ path m n) (V k) ≪≫
        (word (W (m + n)) (W k) ≪≫ path (m + n) k) ≪≫ outputCast =
      leftWord ≪≫ leftPath ≪≫ outputCast := by
    let lifted := cancelPathIso e ((CancelPath.integerPath m n).appendRight (W k))
    let last := path (m + n) k
    have splitPath : leftPath = lifted ≪≫ last :=
      cancelPathIso_append e ((CancelPath.integerPath m n).appendRight (W k)) (CancelPath.integerPath (m + n) k)
    have commute : mergeLeft ≪≫ lifted =
        whiskerRightIso (path m n) (V k) ≪≫ word (W (m + n)) (W k) :=
      cancelPathIso_appendRight e (CancelPath.integerPath m n) (W k)
    rw [splitPath]
    apply Iso.ext
    simpa only [leftWord, firstLeft, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc] using
      congrArg Iso.hom (congrArg (fun i => firstLeft ≪≫ i ≪≫ last ≪≫ outputCast) commute.symm)
  have right : rightWord ≪≫ rightPath = assoc ≪≫
        whiskerLeftIso (V m) (word (W n) (W k) ≪≫ path n k) ≪≫
          (word (W m) (W (n + k)) ≪≫ path m (n + k)) := by
    let lifted := cancelPathIso e ((CancelPath.integerPath n k).prependWord (W m))
    let last := path m (n + k)
    have splitPath : rightPath = lifted ≪≫ last :=
      cancelPathIso_append e ((CancelPath.integerPath n k).prependWord (W m)) (CancelPath.integerPath m (n + k))
    have commute : mergeRight ≪≫ lifted =
        whiskerLeftIso (V m) (path n k) ≪≫ word (W m) (W (n + k)) :=
      cancelPathIso_prependWord e (W m) (CancelPath.integerPath n k)
    rw [splitPath]
    apply Iso.ext
    simpa only [rightWord, firstRight, Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc] using
      congrArg Iso.hom (congrArg (fun i => assoc ≪≫ firstRight ≪≫ i ≪≫ last) commute)
  have paths : leftPath ≪≫ outputCast = inputCast ≪≫ rightPath := integerPath_associativity e m n k
  have words : leftWord ≪≫ inputCast = rightWord := by
    let transport := wordAssociationTransport (signedLetter e) (W m) (W n) (W k)
    have hTransport : transport = inputCast :=
      wordAssociationTransport_eqToIso (signedLetter e) (W m) (W n) (W k)
    have hAssoc : firstLeft ≪≫ mergeLeft ≪≫ transport = rightWord :=
      wordComposition_associativity (signedLetter e) (W m) (W n) (W k)
    exact (congrArg (fun i => leftWord ≪≫ i) hTransport.symm).trans
      ((Iso.trans_assoc firstLeft mergeLeft transport).trans hAssoc)
  have middle : leftWord ≪≫ leftPath ≪≫ outputCast = rightWord ≪≫ rightPath :=
    Eq.trans (congrArg (fun i => leftWord ≪≫ i) paths)
      (Eq.trans (Iso.trans_assoc leftWord inputCast rightPath).symm
        (congrArg (fun i => i ≪≫ rightPath) words))
  exact Eq.trans left (Eq.trans middle right)

/-- The actual nullary integer comparison; its map comes from the normal word for zero. -/
def integerWordUnit (e : a ≌ a) : 𝟙 a ≅ integerWordValue e 0 :=
  (eqToIso (congrArg (loopWordValue e) integerWord_zero)).symm

/-- Word concatenation retains equality transport in its first complete input. -/
theorem wordComposition_transport_left (e : a ≌ a) {xs xs' : List Bool}
    (h : xs = xs') (ys : List Bool) :
    whiskerRightIso (eqToIso (congrArg (loopWordValue e) h)) (loopWordValue e ys) ≪≫
        wordComposition (signedLetter e) xs' ys =
      wordComposition (signedLetter e) xs ys ≪≫
        eqToIso (congrArg (loopWordValue e) (congrArg (fun z => z ++ ys) h)) := by
  cases h
  apply Iso.ext
  simp

/-- Word concatenation retains equality transport in its last complete input. -/
theorem wordComposition_transport_right (e : a ≌ a) (xs : List Bool) {ys ys' : List Bool}
    (h : ys = ys') :
    whiskerLeftIso (loopWordValue e xs) (eqToIso (congrArg (loopWordValue e) h)) ≪≫
        wordComposition (signedLetter e) xs ys' =
      wordComposition (signedLetter e) xs ys ≪≫
        eqToIso (congrArg (loopWordValue e) (congrArg (List.append xs) h)) := by
  cases h
  apply Iso.ext
  simp

private theorem cancelPathIso_retype_eq_refl (e : a ≌ a) {xs ys zs : List Bool}
    (h : xs = zs) (k : ys = zs) (p : CancelPath xs ys) :
    eqToIso (congrArg (loopWordValue e) h.symm) ≪≫ cancelPathIso e p ≪≫
        eqToIso (congrArg (loopWordValue e) k) = Iso.refl (loopWordValue e zs) :=
  Eq.trans (cancelPathIso_retype e h k p).symm
    (cancelPathIso_unique e (p.retype h k) (CancelPath.refl zs))

private theorem compose_unit_reduction {X Y Z T U : a ⟶ a}
    (beginning : X ≅ Y) (composition : Y ≅ Z) (reduction : Z ≅ T) (endCast : T ≅ U)
    {unitor : X ≅ U} {startCast : U ≅ Z}
    (factor : beginning ≪≫ composition = unitor ≪≫ startCast)
    (close : startCast ≪≫ reduction ≪≫ endCast = Iso.refl U) :
    beginning ≪≫ (composition ≪≫ reduction) ≪≫ endCast = unitor := by
  have regroup : beginning ≪≫ (composition ≪≫ reduction) ≪≫ endCast =
      (beginning ≪≫ composition) ≪≫ reduction ≪≫ endCast := by
    apply Iso.ext
    simp only [Iso.trans_hom, Category.assoc]
  have factored : (beginning ≪≫ composition) ≪≫ reduction ≪≫ endCast =
      unitor ≪≫ (startCast ≪≫ reduction ≪≫ endCast) :=
    Eq.trans (congrArg (fun i => i ≪≫ reduction ≪≫ endCast) factor)
      (Iso.trans_assoc unitor startCast (reduction ≪≫ endCast))
  exact Eq.trans regroup
    (Eq.trans factored (Eq.trans (congrArg (fun i => unitor ≪≫ i) close) (Iso.trans_refl unitor)))

/-- The full left-unit equation follows from the actual left unitor and the zero reduction path. -/
theorem integerWordComposition_left_unit (e : a ≌ a) (n : ℤ) :
    whiskerRightIso (integerWordUnit e) (integerWordValue e n) ≪≫
        integerWordComposition e 0 n ≪≫ eqToIso (congrArg (integerWordValue e) (zero_add n)) =
      λ_ (integerWordValue e n) := by
  let L := loopWordValue e
  let w := integerWord n
  let h : integerWord 0 ++ w = w := by rw [integerWord_zero, List.nil_append]
  let k : integerWord (0 + n) = w := congrArg integerWord (zero_add n)
  let p := CancelPath.integerPath 0 n
  let reduction := cancelPathIso e p
  let composition := wordComposition (signedLetter e) (integerWord 0) w
  let unitalWord := wordComposition (signedLetter e) [] w
  let unitIso : 𝟙 a ≅ L (integerWord 0) := eqToIso (congrArg L integerWord_zero.symm)
  let startCast : L w ≅ L (integerWord 0 ++ w) := eqToIso (congrArg L h.symm)
  let endCast : L (integerWord (0 + n)) ≅ L w := eqToIso (congrArg (integerWordValue e) (zero_add n))
  let beginning := whiskerRightIso unitIso (L w)
  have transported : beginning ≪≫ composition = unitalWord ≪≫ startCast :=
    wordComposition_transport_left e integerWord_zero.symm w
  have factor : beginning ≪≫ composition = (λ_ (L w)) ≪≫ startCast :=
    Eq.trans transported (congrArg (fun i => i ≪≫ startCast) (wordComposition_left_unit (signedLetter e) w))
  have closed : startCast ≪≫ reduction ≪≫ endCast = Iso.refl (L w) :=
    cancelPathIso_retype_eq_refl e h k p
  change beginning ≪≫ (composition ≪≫ reduction) ≪≫ endCast = λ_ (L w)
  exact compose_unit_reduction beginning composition reduction endCast factor closed

/-- The full right-unit equation keeps the actual original right unitor and append-nil transport. -/
theorem integerWordComposition_right_unit (e : a ≌ a) (n : ℤ) :
    whiskerLeftIso (integerWordValue e n) (integerWordUnit e) ≪≫
        integerWordComposition e n 0 ≪≫ eqToIso (congrArg (integerWordValue e) (add_zero n)) =
      ρ_ (integerWordValue e n) := by
  let L := loopWordValue e
  let w := integerWord n
  let h : w ++ integerWord 0 = w := by rw [integerWord_zero, List.append_nil]
  let k : integerWord (n + 0) = w := congrArg integerWord (add_zero n)
  let p := CancelPath.integerPath n 0
  let reduction := cancelPathIso e p
  let composition := wordComposition (signedLetter e) w (integerWord 0)
  let unitalWord := wordComposition (signedLetter e) w []
  let unitIso : 𝟙 a ≅ L (integerWord 0) := eqToIso (congrArg L integerWord_zero.symm)
  let startCast : L w ≅ L (w ++ integerWord 0) := eqToIso (congrArg L h.symm)
  let endCast : L (integerWord (n + 0)) ≅ L w := eqToIso (congrArg (integerWordValue e) (add_zero n))
  let nilCast : L (w ++ []) ≅ L w := eqToIso (congrArg L (List.append_nil w))
  let wordCast : L (w ++ []) ≅ L (w ++ integerWord 0) :=
    eqToIso (congrArg L (congrArg (List.append w) integerWord_zero.symm))
  let beginning := whiskerLeftIso (L w) unitIso
  have transported : beginning ≪≫ composition = unitalWord ≪≫ wordCast :=
    wordComposition_transport_right e w integerWord_zero.symm
  have splitCast : nilCast ≪≫ startCast = wordCast :=
    eqToIso_trans (congrArg L (List.append_nil w)) (congrArg L h.symm)
  have unitor : unitalWord ≪≫ nilCast = ρ_ (L w) :=
    Eq.trans (congrArg (fun i => unitalWord ≪≫ i) (wordRightUnitTransport_eqToIso (signedLetter e) w).symm)
      (wordComposition_right_unit (signedLetter e) w)
  have factor : beginning ≪≫ composition = (ρ_ (L w)) ≪≫ startCast :=
    Eq.trans transported (Eq.trans (congrArg (fun i => unitalWord ≪≫ i) splitCast.symm)
      (Eq.trans (Iso.trans_assoc unitalWord nilCast startCast).symm
        (congrArg (fun i => i ≪≫ startCast) unitor)))
  have closed : startCast ≪≫ reduction ≪≫ endCast = Iso.refl (L w) :=
    cancelPathIso_retype_eq_refl e h k p
  change beginning ≪≫ (composition ≪≫ reduction) ≪≫ endCast = ρ_ (L w)
  exact compose_unit_reduction beginning composition reduction endCast factor closed

end CategoryTheory.Bicategory.CoherentLoop
