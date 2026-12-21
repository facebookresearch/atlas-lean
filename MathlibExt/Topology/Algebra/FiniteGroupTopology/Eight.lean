/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Spaces
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-!
# Two group topologies on the group of order eight with cyclic factors of orders four and two
-/

public noncomputable section
open Set Function Topology
namespace Topology.FiniteGroupTopology

local notation "C₂" => Multiplicative (ZMod 2)
local notation "C₄" => Multiplicative (ZMod 4)
local notation "G" => C₄ × C₂

/-- **Parity map on $C_4\times C_2$.** The homomorphism $(u,v)\mapsto(u\bmod 2,v)$. -/
@[expose]
def parity : G →* C₂ × C₂ :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative.prodMap (.id _)

lemma parity_onto : Surjective parity := Prod.map_surjective.mpr
  ⟨ZMod.castHom_surjective (by decide : 2 ∣ 4),surjective_id⟩

/-- **Kernel of the parity map.** The normal subgroup `parity.ker` of $C_4\times C_2$. -/
@[expose]
def squareKernel : Normals G := ⟨parity.ker,inferInstance⟩

/-- **Kernel of the first projection.** The normal subgroup of $C_4\times C_2$ that is the kernel of
$(u,v)\mapsto u$. -/
@[expose]
def shortKernel : Normals G := ⟨(MonoidHom.fst C₄ C₂).ker,inferInstance⟩

private lemma proj_onto : Surjective (MonoidHom.fst C₄ C₂) := fun x => ⟨(x,1),rfl⟩

lemma square_set (x : G) : x ∈ squareKernel.val ↔ ∃ y : G, y^2 = x := by
  change parity x = 1 ↔ ∃ y : G, y^2 = x
  revert x; decide

lemma short_set (x : G) : x ∈ shortKernel.val ↔ x.1 = 1 := Iff.rfl

/-- **Two topologies on the same group of order eight have different Hausdorff quotient groups.**
For $C_4\times C_2$, use as normal kernel either its subgroup of squares or its short cyclic
factor. Reduction of the first coordinate modulo two identifies the first quotient with
$C_2\times C_2$; projection to the first coordinate identifies the second with $C_4$.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
The exercise does not prescribe this example. -/
theorem two_quotients :
    (∃ e : G ⧸ squareKernel.val ≃* C₂ × C₂, ∀ x, e (QuotientGroup.mk x) = parity x) ∧
    (∃ e : G ⧸ shortKernel.val ≃* C₄, ∀ x, e (QuotientGroup.mk x) = x.1) :=
  ⟨⟨QuotientGroup.quotientKerEquivOfSurjective parity parity_onto,fun _ => rfl⟩,
   ⟨QuotientGroup.quotientKerEquivOfSurjective _ proj_onto,fun _ => rfl⟩⟩

private lemma four_cards : Nat.card (G ⧸ squareKernel.val) = 4 ∧
    Nat.card (G ⧸ shortKernel.val) = 4 := by
  obtain ⟨⟨a,_⟩,⟨b,_⟩⟩ := two_quotients
  rw [Nat.card_congr a.toEquiv,Nat.card_congr b.toEquiv]
  change Nat.card (ZMod 2 × ZMod 2) = 4 ∧ Nat.card (ZMod 4) = 4; simp

lemma equal_sizes : Nat.card squareKernel.val = Nat.card shortKernel.val := by
  have a := squareKernel.val.card_eq_card_quotient_mul_card_subgroup
  have b := shortKernel.val.card_eq_card_quotient_mul_card_subgroup
  rw [four_cards.1] at a; rw [four_cards.2] at b; omega

lemma class_sizes : Nat.card squareKernel.val = 2 ∧ Nat.card shortKernel.val = 2 := by
  have h := squareKernel.val.card_eq_card_quotient_mul_card_subgroup
  have order : Nat.card G = 8 := by change Nat.card (ZMod 4 × ZMod 2) = 8; simp
  rw [order,four_cards.1] at h; have a : Nat.card squareKernel.val = 2 := by omega
  exact ⟨a,equal_sizes.symm.trans a⟩

private lemma no_carrier :
    ¬ ∃ e : G ≃* G, squareKernel.val.map e.toMonoidHom = shortKernel.val := by
  rintro ⟨e,h⟩; let g : G := (Multiplicative.ofAdd 1,1)
  have mem : g^2 ∈ shortKernel.val := by
    rw [← h]; exact ⟨(e.symm g)^2,(square_set _).mpr ⟨_,rfl⟩,by simp⟩
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))^2 ≠ 1) ((short_set _).mp mem)

/-- **Two topologies on a group of order eight agree as spaces but not as topological groups.**
On $C_4\times C_2$, the coset topologies from the subgroup of squares and the short cyclic factor
both have four indistinguishability classes of size two. Their spaces are homeomorphic, but no
group automorphism is a homeomorphism from the first topology to the second.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
theorem eight_distinction :
    Nonempty (@Homeomorph G G (partition squareKernel).1 (partition shortKernel).1) ∧
    IsEmpty (@ContinuousMulEquiv G (partition squareKernel).1 G (partition shortKernel).1 _ _) := by
  constructor
  · exact (space_iso_iff squareKernel shortKernel).mpr
      ⟨four_cards.1.trans four_cards.2.symm,equal_sizes⟩
  · refine ⟨fun e => no_carrier ?_⟩
    have k := (group_iso_iff (partition squareKernel) (partition shortKernel)).mp ⟨e⟩
    simpa only [kernel_partition] using k

end Topology.FiniteGroupTopology
