/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Data.ZMod.Basic

/-!
# Actual characteristic-two degree-one cyclic characters

The residue of the exponent modulo two, multiplied by a coefficient vector,
is an additive character of every even cyclic group. Its native H1 class
has that vector as its generator reader. The coefficient law uses native
cocycle maps and the actual H1 projection square.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace groupCohomology

variable {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
variable [AddCommGroup W] [Module (ZMod 2) W]

def evenCyclicCharacter (n : ℕ) (hn : 2 ∣ n) (v : V) :
    Additive (Multiplicative (ZMod n)) →+ V where
  toFun g := (ZMod.castHom hn (ZMod 2)) g.toMul.toAdd • v
  map_zero' := by rw [map_zero, zero_smul]
  map_add' g h := by rw [map_add, add_smul]

def cyclicCharacterCocycle (n : ℕ) (hn : 2 ∣ n) (v : V) :
    cocycles₁ (Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) V) :=
  (cocycles₁IsoOfIsTrivial _).inv (evenCyclicCharacter n hn v)

def cyclicCharacterClass (n : ℕ) (hn : 2 ∣ n) (v : V) :
    H1 (Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) V) :=
  H1π _ (cyclicCharacterCocycle n hn v)

lemma cyclicCharacterClass_reader (n : ℕ) (hn : 2 ∣ n) (v : V) :
    (H1IsoOfIsTrivial (Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) V)).hom
        (cyclicCharacterClass n hn v) (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod n))) = v := by
  rw [cyclicCharacterClass, H1IsoOfIsTrivial_H1π_apply_apply]
  change (ZMod.castHom hn (ZMod 2)) (1 : ZMod n) • v = v
  rw [map_one, one_smul]

lemma cyclicCharacterClass_nonzero (n : ℕ) (hn : 2 ∣ n) (v : V) (hv : v ≠ 0) :
    cyclicCharacterClass n hn v ≠ 0 := by
  intro hz
  have h := congrArg (fun x => (H1IsoOfIsTrivial
    (Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) V)).hom x
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod n)))) hz
  rw [cyclicCharacterClass_reader, map_zero] at h
  exact hv h

lemma cyclicCharacterClass_coefficient (n : ℕ) (hn : 2 ∣ n)
    (f : Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) V ⟶
      Rep.trivial (ZMod 2) (Multiplicative (ZMod n)) W) (v : V) :
    map (MonoidHom.id _) f 1 (cyclicCharacterClass n hn v) =
      cyclicCharacterClass n hn (f.hom v) := by
  have h := congrArg (fun a => a (cyclicCharacterCocycle n hn v)) (H1π_comp_map (MonoidHom.id _) f)
  have hC : mapCocycles₁ (MonoidHom.id _) f (cyclicCharacterCocycle n hn v) =
      cyclicCharacterCocycle n hn (f.hom v) := by
    apply Subtype.ext
    funext g
    change f.hom ((ZMod.castHom hn (ZMod 2)) g.toAdd • v) =
      (ZMod.castHom hn (ZMod 2)) g.toAdd • f.hom v
    exact f.hom.map_smul _ _
  change map (MonoidHom.id _) f 1 (cyclicCharacterClass n hn v) =
    H1π _ (mapCocycles₁ (MonoidHom.id _) f (cyclicCharacterCocycle n hn v)) at h
  rw [h, hC]

end groupCohomology
