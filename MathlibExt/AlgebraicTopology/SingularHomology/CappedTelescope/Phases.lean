/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Marking a tower of cyclic groups by its points on the circle

The stage coordinate used for the capped telescope is the additive phase $a/p^i$ modulo one.
-/

@[expose] public noncomputable section
open CategoryTheory Limits

namespace CappedTelescope

abbrev Phase (p : ℕ) := AddCommGroup.primaryComponent UnitAddCircle p

variable (p : ℕ) [NeZero p]

def angle (i : ℕ) : ZMod (p ^ i) →+ Phase p :=
  (ZMod.toAddCircle (N := p ^ i)).codRestrict _ fun a => ⟨i, by
    rw [← map_nsmul, ZModModule.char_nsmul_eq_zero (p ^ i) a, map_zero]⟩

lemma angle_int (i : ℕ) (a : ℤ) : (angle p i (a : ZMod (p ^ i))).val =
    (↑((a : ℝ) / (p : ℝ) ^ i) : UnitAddCircle) := by
  change ZMod.toAddCircle _ = _; rw [ZMod.toAddCircle_intCast, Nat.cast_pow]

lemma angle_injective (i : ℕ) : Function.Injective (angle p i) := fun _ _ h =>
  ZMod.toAddCircle_injective (p ^ i) (congrArg Subtype.val h)

lemma angle_next (i : ℕ) (a : ℤ) : angle p (i + 1) ((p * a : ℤ) : ZMod (p ^ (i + 1))) =
    angle p i a := by
  apply Subtype.ext; rw [angle_int, angle_int]; congr 1; push_cast
  have hn : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [pow_succ]; field_simp

lemma angle_cover (x : Phase p) : ∃ i a, angle p i a = x := by
  obtain ⟨i, hi⟩ := x.property
  obtain ⟨a, -, ha⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℝ)) (pow_pos (NeZero.pos p) i)).mp hi
  refine ⟨i, (a : ZMod (p ^ i)), Subtype.ext ?_⟩
  change ZMod.toAddCircle _ = _; rw [ZMod.toAddCircle_natCast]; simpa using ha

variable (D : ℕ ⥤ AddCommGrpCat.{0}) (e : ∀ i, D.obj i ≃+ ZMod (p ^ i))
    (step : ∀ (i : ℕ) (a : ℤ), e (i + 1) (D.map (homOfLE (Nat.le_succ i)) ((e i).symm a)) =
      (p * a : ℤ))

def phaseCocone : Cocone D := by
  let l (i : ℕ) : D.obj i ⟶ AddCommGrpCat.of (Phase p) :=
    AddCommGrpCat.ofHom ((angle p i).comp (e i).toAddMonoidHom)
  exact { pt := AddCommGrpCat.of (Phase p), ι := NatTrans.ofSequence l (by
    intro i; ext x
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e i x)
    have hx : (e i).symm a = x := (e i).symm_apply_eq.mpr ha
    change angle p (i + 1) (e _ (D.map _ x)) = angle p i (e i x)
    rw [← hx, step, AddEquiv.apply_symm_apply, angle_next]) }

/-- **Colimit criterion for marked cyclic stages of a Prüfer telescope.** Suppose the
$i$th abelian group of a sequential diagram is identified with the residues modulo $p^i$,
and the transition takes the class of $a$ to the class of $pa$. The maps sending a class to
its angle $a/p^i$ modulo one exhibit the subgroup of the circle killed by powers of $p$ as
the colimit, including the trivial initial stage.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Examples 3F.2 and 3F.4, printed pp. 311–312, for the cyclic
union at a prime. The marked criterion for an arbitrary positive multiplier is derived here. -/
def phaseColimit : IsColimit (phaseCocone p D e step) := by
  let _ : CreatesColimit D (forget AddCommGrpCat) := createsColimitOfReflectsIsomorphismsOfPreserves
  apply isColimitOfReflects (forget AddCommGrpCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x; obtain ⟨i, a, ha⟩ := angle_cover p x
    exact ⟨i, (e i).symm a, ha.symm.trans (congrArg (angle p i) ((e i).apply_symm_apply a).symm)⟩
  · intro i x y h; exact ⟨i, 𝟙 _, congrArg _ ((e i).injective (angle_injective p i h))⟩

end CappedTelescope
