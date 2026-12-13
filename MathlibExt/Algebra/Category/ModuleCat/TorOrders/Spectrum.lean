/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Torsion
public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The exact element orders in integral Tor
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped AddSubgroup
namespace ModuleCat.TorOrders
local notation "T" => Tor (ModuleCat ℤ) 1
variable {A B : ModuleCat.{0} ℤ} (n : ℕ)

lemma map_injective (f : A ⟶ B) [Mono f] (M : ModuleCat.{0} ℤ) :
    Function.Injective (((T).obj M).map f) := by
  let S := ShortComplex.cokernelSequence f
  have h : S.ShortExact := { exact := ShortComplex.cokernelSequence_exact f
                             mono_f := inferInstanceAs (Mono f) }
  have hm := right_mono (S := S) M h
  exact (ModuleCat.mono_iff_injective (((T).obj M).map f)).mp hm

def witness (hn : 0 < n) (i : ModuleCat.of ℤ (ZMod n) ⟶ B) : A[n] →+ ((T).obj A).obj B :=
  (((T).obj A).map i).hom.toAddMonoidHom.comp (cyclicEquiv n A hn).symm.toAddMonoidHom

lemma witness_apply (hn : 0 < n) (i : ModuleCat.of ℤ (ZMod n) ⟶ B) (a : A[n]) :
    witness n hn i a = ((T).obj A).map i ((cyclicEquiv n A hn).symm a) := by unfold witness; rfl

/-- **An embedded cyclic subgroup carries first Tor classes of prescribed order.**
If $i:\mathbb Z/n\hookrightarrow B$ is injective for $n>0$, the induced map embeds
$A[n]$ into $\operatorname{Tor}^{\mathbb Z}_1(A,B)$. Take the unique cyclic-coefficient
class with the prescribed boundary, then apply $i$ in the second argument. The order of
each image is exactly the order of the chosen element in $A$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267, for the existence of common orders. This marked embedding
is derived here using the cyclic calculation of Proposition 3A.5(1, 5), printed p. 265. -/
lemma witness_order (hn : 0 < n) (i : ModuleCat.of ℤ (ZMod n) ⟶ B) [Mono i] (a : A[n]) :
    addOrderOf (witness n hn i a) = addOrderOf a.val := by
  have inj : Function.Injective (witness n hn i (A := A)) :=
    (map_injective i A).comp (cyclicEquiv n A hn).symm.injective
  exact (addOrderOf_injective _ inj a).trans (addOrderOf_injective
    (AddSubgroup.torsionBy A n).subtype Subtype.val_injective a).symm

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

private abbrev multiple (b : H) (hb : addOrderOf b = n) : {f : ℤ →+ H // f n = 0} :=
  ⟨zmultiplesHom H b, by rw [zmultiplesHom_apply, ← hb, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩

def cyclicLeg (b : H) (hb : addOrderOf b = n) : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ H :=
  ModuleCat.ofHom (ZMod.lift n (multiple n b hb)).toIntLinearMap

lemma cyclicLeg_one (b : H) (hb : addOrderOf b = n) : cyclicLeg n b hb 1 = b := by
  change ZMod.lift n (multiple n b hb) (1 : ZMod n) = b
  simpa only [Int.cast_one, multiple, zmultiplesHom_apply, one_zsmul] using
    ZMod.lift_coe n (multiple n b hb) (1 : ℤ)

lemma cyclicLeg_mono (b : H) (hb : addOrderOf b = n) : Mono (cyclicLeg n b hb) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  change Function.Injective (ZMod.lift n (multiple n b hb))
  apply (ZMod.lift_injective n).mpr; intro k hk
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
  rw [← hb]; exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hk

/-- **The positive orders in integral Tor are exactly the common orders of the inputs.**
For abelian groups $A,B$ and a positive integer $n$, an element of exact order $n$ exists
in $\operatorname{Tor}^{\mathbb Z}_1(A,B)$ if and only if an element of exact order $n$ exists
in each of $A$ and $B$. This includes composite orders and the order-one zero element, and
there is no finite-generation assumption on either group.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267. -/
theorem exists_order_iff (G H : Type) [AddCommGroup G] [AddCommGroup H] (hn : 0 < n) :
    (∃ x : ((T).obj (ModuleCat.of ℤ G)).obj (ModuleCat.of ℤ H), addOrderOf x = n) ↔
      (∃ a : G, addOrderOf a = n) ∧ (∃ b : H, addOrderOf b = n) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := first_order (ModuleCat.of ℤ G) (ModuleCat.of ℤ H) x
    obtain ⟨b, hb⟩ := second_order (ModuleCat.of ℤ G) (ModuleCat.of ℤ H) x
    exact ⟨⟨a, ha.trans hx⟩, ⟨b, hb.trans hx⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let a' : G[n] := ⟨a, AddSubgroup.torsionBy.nsmul_iff.mpr (ha ▸ addOrderOf_nsmul_eq_zero a)⟩
    let _ := cyclicLeg_mono n b hb
    exact ⟨witness (A := ModuleCat.of ℤ G) n hn (cyclicLeg n b hb) a',
      (witness_order (A := ModuleCat.of ℤ G) n hn (cyclicLeg n b hb) a').trans ha⟩

end ModuleCat.TorOrders
