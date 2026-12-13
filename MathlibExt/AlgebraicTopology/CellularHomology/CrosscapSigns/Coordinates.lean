/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Chains
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Coordinates on cycles and on a quotient by twice a marked diagonal
-/

public noncomputable section
namespace CellularHomology.CrosscapSigns

variable {J : Type} [DecidableEq J]
abbrev Away (a : J) := {i : J // i ≠ a}

abbrev drop (a : J) (x : J → ℤ) : Away a → ℤ := fun i => x i
abbrev pad (a : J) (y : Away a → ℤ) (i : J) : ℤ := if h : i = a then 0 else y ⟨i, h⟩

variable {g : ℕ} (e : Fin g → Bool)

abbrev Cycles := (lower e).ker

lemma cycle_total (x : Edges g) : x ∈ Cycles e ↔ negTotal e x = 0 := by
  rw [LinearMap.mem_ker, lower_apply, mul_eq_zero]; simp

lemma fill_cycle (a : Fin g) (ha : e a = true) (y : Away a → ℤ) :
    pad a y - negTotal e (pad a y) • edge a ∈ Cycles e := by
  rw [LinearMap.mem_ker, map_sub, map_zsmul, lower_edge, lower_apply]
  simp [sgn, unitSign, ha]; ring

private lemma concentrate (a : J) (x : J → ℤ) (h : ∀ i, i ≠ a → x i = 0) :
    x = x a • Pi.single a (1 : ℤ) := by
  funext i; by_cases hi : i = a <;> simp [hi, h]

/-- **A reversing crosscap determines its edge coordinate on every cycle.**
For any integral sign character with a reversing edge $a$, deleting coordinate $a$ is an
additive isomorphism from the cellular $1$-cycles to all integral vectors on the other edges.
The deleted entry is minus the sum over the other reversing edges.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation system. The marked cycle coordinates
for general sign characters are derived here. -/
def cycleCoordinates (a : Fin g) (ha : e a = true) : Cycles e ≃+ (Away a → ℤ) := by
  let f : Cycles e →+ (Away a → ℤ) := AddMonoidHom.mk' (fun x => drop a x.val) (fun _ _ => rfl)
  apply AddEquiv.ofBijective f; constructor
  · apply (injective_iff_map_eq_zero f).mpr; intro x h
    have hx := concentrate a x.val (fun i hi => congrFun h ⟨i, hi⟩)
    have hz := x.property; rw [LinearMap.mem_ker, hx, map_zsmul, lower_edge] at hz
    have v : x.val a = 0 := by simpa [sgn, unitSign, ha, zsmul_eq_mul] using hz
    apply Subtype.ext; rw [hx, v, zero_zsmul]; rfl
  · intro y; refine ⟨⟨_, fill_cycle e a ha y⟩, ?_⟩
    funext i; change pad a y i - negTotal e (pad a y) • edge a i = y i
    simp [pad, i.property, edge]

lemma cycleCoordinates_apply (a : Fin g) (ha : e a = true) (x : Cycles e) :
    cycleCoordinates e a ha x = drop a x.val := by rw [cycleCoordinates]; rfl

-- Kernel comparison used for the native homology quotients below.
def commonQuotient {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (q : U →+ W) (hf : Function.Surjective f) (hq : Function.Surjective q)
    (ker : ∀ x, f x = 0 ↔ q x = 0) : V ≃+ W :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (show f.ker = q.ker from AddSubgroup.ext ker)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq))

lemma commonQuotient_apply {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (q : U →+ W) (hf hq ker) (x : U) : commonQuotient f q hf hq ker (f x) = q x := by
  let t := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  let h := show f.ker = q.ker from AddSubgroup.ext ker
  let u := (QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective q hq)
  change u (t.symm (t (QuotientAddGroup.mk x))) = _; rw [t.symm_apply_apply]; rfl

end CellularHomology.CrosscapSigns
