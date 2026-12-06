/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for the decidability of integrability (Kourovka Notebook Problem 21.32)

Three tables exercise the two conditions of `IsIntegrableGroupTable`:

* the padded table of addition modulo three is integrable (its group is the derived subgroup of the
  symmetric group on three letters);
* a two-element monoid table is not integrable, because it is not the table of a group;
* the multiplication table of the symmetric group on three letters is the table of a group but is
  not integrable. That group has trivial center and only inner automorphisms, so conjugation
  inside any group `H` with `[H, H]` isomorphic to it gives a homomorphism from `H` to it that is
  the isomorphism on `[H, H]`; composed with the sign, it would be a homomorphism to a commutative
  group that is trivial on `[H, H]` but not on the element of `[H, H]` that corresponds to a
  transposition.

The decision procedure of `integrabilityDecidable_holds` accepts the first table and rejects the
other two.
-/

namespace MathlibExtTest.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32

open MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32Wanted
open Equiv
open scoped commutatorElement

/-- The derived subgroup of the symmetric group on three letters has order three. -/
lemma card_commutator_perm_fin_three : Nat.card (commutator (Equiv.Perm (Fin 3))) = 3 := by
  have hle : Nat.card (commutator (Equiv.Perm (Fin 3))) ∣ 3 := by
    have := Subgroup.card_dvd_of_le (alternatingGroup.commutator_perm_le (α := Fin 3))
    rw [nat_card_alternatingGroup] at this
    simpa [Nat.factorial] using this
  have hne : Nat.card (commutator (Equiv.Perm (Fin 3))) ≠ 1 := by
    intro h
    rw [Subgroup.card_eq_one] at h
    have hmem : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (0 : Fin 3) 2⁆ ∈
        commutator (Equiv.Perm (Fin 3)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [h, Subgroup.mem_bot] at hmem
    revert hmem
    decide
  rcases (Nat.dvd_prime Nat.prime_three).1 hle with h | h
  · exact absurd h hne
  · exact h

/-- Two groups of order three are isomorphic. -/
lemma nonempty_mulEquiv_of_card_eq_three {G G' : Type*} [Group G] [Group G']
    (hG : Nat.card G = 3) (hG' : Nat.card G' = 3) : Nonempty (G ≃* G') :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ⟨mulEquivOfPrimeCardEq hG hG'⟩

/-- Addition modulo three, as a group structure on `Fin 3`. -/
abbrev cyclicThree : Group (Fin 3) := inferInstanceAs (Group (Multiplicative (Fin 3)))

/-- The table of addition modulo three, padded with entries that the predicate ignores. -/
def tableThree : List (List ℕ) := [[0, 1, 2, 7], [1, 2, 0], [2, 0, 1, 5, 5]]

-- The cyclic group of order three is the derived subgroup of the symmetric group on three letters,
-- so its table is integrable; entries of a row beyond index `2` are ignored.
lemma tableThree_integrable : IsIntegrableGroupTable tableThree :=
  ⟨cyclicThree, by decide, Equiv.Perm (Fin 3), inferInstance, inferInstance,
    @nonempty_mulEquiv_of_card_eq_three _ (Fin 3) _ cyclicThree card_commutator_perm_fin_three
      (by simp)⟩

-- If `b * b = b` in a group, then `b` is the identity, so `a * b = a`.
private lemma mul_eq_self_of_mul_self {G : Type*} [Group G] (a b : G) (h : b * b = b) :
    a * b = a := by
  rw [mul_eq_left.mp h, mul_one]

/-- A two-element monoid table without inverses: `1 * 1 = 1` but `0 * 1 = 1`. -/
def tableMonoid : List (List ℕ) := [[0, 1], [1, 1]]

-- This table is not the table of any group, so it is not integrable.
lemma tableMonoid_not_integrable : ¬ IsIntegrableGroupTable tableMonoid := by
  rintro ⟨inst, h, -⟩
  have h11 := h ⟨1, by decide⟩ ⟨1, by decide⟩
  have h01 := h ⟨0, by decide⟩ ⟨1, by decide⟩
  have hsq : inst.mul ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨1, by decide⟩ := Fin.ext h11
  have := @mul_eq_self_of_mul_self (Fin 2) inst ⟨0, by decide⟩ ⟨1, by decide⟩ hsq
  have h01' : ((inst.mul ⟨0, by decide⟩ ⟨1, by decide⟩ : Fin 2) : ℕ) = 0 :=
    congrArg Fin.val this
  rw [h01'] at h01
  exact absurd h01 (by decide)

/-- A group with trivial center, only inner automorphisms and a nontrivial homomorphism `s` to a
commutative group is not isomorphic to the derived subgroup of any group: conjugation gives a
homomorphism `φ` from `H` to it that agrees with the isomorphism on `[H, H]`, and `s ∘ φ` is
trivial on `[H, H]`. -/
private lemma not_commutator_of_complete {G : Type*} [Group G]
    (hZ : ∀ g : G, (∀ x, g * x = x * g) → g = 1)
    (hA : ∀ α : G ≃* G, ∃ g, ∀ x, α x * g = g * x)
    {A : Type*} [CommGroup A] (s : G →* A) (hs : ∃ x, s x ≠ 1)
    {H : Type*} [Group H] (e : commutator H ≃* G) : False := by
  have huniq : ∀ (β : G → G) (c d : G), (∀ x, β x * c = c * x) → (∀ x, β x * d = d * x) →
      c = d := by
    intro β c d hc hd
    have := hZ (d⁻¹ * c) fun x => by
      calc d⁻¹ * c * x = d⁻¹ * (β x * c) := by rw [mul_assoc, hc]
        _ = d⁻¹ * (β x * d) * (d⁻¹ * c) := by group
        _ = x * (d⁻¹ * c) := by rw [hd]; group
    exact (inv_mul_eq_one.mp this).symm
  let α : H → G ≃* G := fun h => (e.symm.trans (MulAut.conjNormal h)).trans e
  have hαmul : ∀ h k x, α (h * k) x = α h (α k x) := by
    intro h k x
    simp [α, MulAut.mul_apply]
  choose φ hφ using fun h => hA (α h)
  have hφmul : ∀ h k, φ (h * k) = φ h * φ k := by
    intro h k
    refine huniq (α (h * k)) _ _ (hφ (h * k)) fun x => ?_
    rw [hαmul, ← mul_assoc, hφ h, mul_assoc, hφ k, mul_assoc]
  have hφe : ∀ d : commutator H, φ d = e d := by
    intro d
    refine huniq (α d) _ _ (hφ d) fun x => ?_
    apply e.symm.injective
    ext
    simp [α]
  let ψ : H →* A := s.comp (MonoidHom.mk' φ hφmul)
  obtain ⟨x, hx⟩ := hs
  have hker : commutator H ≤ ψ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨p, q, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
      map_inv, map_inv, mul_comm (ψ p) (ψ q)]
    group
  have h1 : ψ (e.symm x) = 1 := MonoidHom.mem_ker.mp (hker (e.symm x).2)
  have h2 : ψ (e.symm x) = s x := by
    change s (φ (e.symm x)) = s x
    rw [hφe, MulEquiv.apply_symm_apply]
  exact hx (h2.symm.trans h1)

/-- Every automorphism of the symmetric group on three letters is inner: it is determined by the
images of the transpositions `swap 0 1` and `swap 1 2`, which are two distinct elements of order
two, and conjugation moves `swap 0 1` and `swap 1 2` to any such pair. -/
private lemma perm_three_inner (α : Perm (Fin 3) ≃* Perm (Fin 3)) :
    ∃ g, ∀ x, α x * g = g * x := by
  have key : ∀ u v : Perm (Fin 3), u * u = 1 ∧ v * v = 1 ∧ u ≠ 1 ∧ v ≠ 1 ∧ u ≠ v →
      ∃ g : Perm (Fin 3), u * g = g * swap 0 1 ∧ v * g = g * swap 1 2 := by
    decide
  have gen : ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 ∨ x = swap 1 2 ∨ x = swap 0 1 * swap 1 2 ∨
      x = swap 1 2 * swap 0 1 ∨ x = swap 0 1 * swap 1 2 * swap 0 1 := by
    decide
  have h1 : ∀ y : Perm (Fin 3), y * y = 1 → y ≠ 1 → α y * α y = 1 ∧ α y ≠ 1 := fun y hy hy1 =>
    ⟨by rw [← map_mul, hy, map_one], fun h => hy1 (α.injective (h.trans (map_one α).symm))⟩
  obtain ⟨ha1, ha2⟩ := h1 (swap 0 1) (by decide) (by decide)
  obtain ⟨hb1, hb2⟩ := h1 (swap 1 2) (by decide) (by decide)
  obtain ⟨g, hga, hgb⟩ :=
    key _ _ ⟨ha1, hb1, ha2, hb2, fun h => absurd (α.injective h) (by decide)⟩
  have hmul : ∀ x y, α x * g = g * x → α y * g = g * y → α (x * y) * g = g * (x * y) := by
    intro x y hx hy
    rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  refine ⟨g, fun x => ?_⟩
  rcases gen x with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact hga
  · exact hgb
  · exact hmul _ _ hga hgb
  · exact hmul _ _ hgb hga
  · exact hmul _ _ (hmul _ _ hga hgb) hga

/-- The symmetric group on three letters is not isomorphic to the derived subgroup of any group. -/
lemma not_commutator_perm_three {H : Type*} [Group H] (e : commutator H ≃* Perm (Fin 3)) :
    False :=
  not_commutator_of_complete (by decide) perm_three_inner Perm.sign
    ⟨swap 0 1, by rw [Perm.sign_swap (by decide)]; decide⟩ e

/-- The elements of the symmetric group on three letters, numbered from `0` to `5`. -/
def permsThree : List (Perm (Fin 3)) :=
  [1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1, swap 0 1, swap 0 2, swap 1 2]

/-- The numbering `permsThree` as an equivalence. -/
def permsThreeEquiv : Fin 6 ≃ Perm (Fin 3) where
  toFun i := permsThree.getD i 1
  invFun p := Fin.ofNat 6 (permsThree.idxOf p)
  left_inv := by decide
  right_inv := by decide

/-- The multiplication table of the symmetric group on three letters in the numbering
`permsThree`. -/
def tableSymThree : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [3, 5, 4, 0, 2, 1],
    [4, 3, 5, 1, 0, 2], [5, 4, 3, 2, 1, 0]]

-- The numbering turns products in the table into products of permutations.
private lemma permsThree_entry : ∀ i j : Fin 6,
    permsThree.getD ((tableSymThree.getD i []).getD j 0) 1 =
      permsThreeEquiv i * permsThreeEquiv j := by
  decide

-- `tableSymThree` is the table of a group: the first condition of `IsIntegrableGroupTable` holds.
lemma tableSymThree_isGroupTable : ∃ inst : Group (Fin tableSymThree.length),
    ∀ i j : Fin tableSymThree.length,
      ((inst.mul i j : Fin tableSymThree.length) : ℕ) = (tableSymThree.getD i []).getD j 0 :=
  ⟨permsThreeEquiv.group, by decide⟩

-- But it is not integrable: the symmetric group on three letters is not a derived subgroup.
lemma tableSymThree_not_integrable : ¬ IsIntegrableGroupTable tableSymThree := by
  rintro ⟨inst, h, H, instH, -, ⟨e⟩⟩
  let f : @MulEquiv (Fin tableSymThree.length) (Perm (Fin 3)) inst.toMul _ :=
    @MulEquiv.mk _ _ inst.toMul _ permsThreeEquiv fun i j =>
      (congrArg (fun n : ℕ => permsThree.getD n 1) (h i j)).trans (permsThree_entry i j)
  exact not_commutator_perm_three (@MulEquiv.trans _ _ _ _ inst.toMul _ e f)

-- A computable function accepts the integrable table and rejects the two others, one of which is
-- a group table.
example : ∃ f : List (List ℕ) → Bool, Computable f ∧ f tableThree = true ∧
    f tableMonoid = false ∧ f tableSymThree = false := by
  obtain ⟨D, hD⟩ := integrabilityDecidable_holds
  exact ⟨fun t => decide (IsIntegrableGroupTable t), hD, decide_eq_true tableThree_integrable,
    decide_eq_false tableMonoid_not_integrable, decide_eq_false tableSymThree_not_integrable⟩

-- Non-integrability is decidable as well, and integrability is semi-decidable.
example : ComputablePred fun t => ¬ IsIntegrableGroupTable t :=
  integrabilityDecidable_holds.not

example : REPred IsIntegrableGroupTable :=
  integrabilityDecidable_holds.to_re

end MathlibExtTest.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32
