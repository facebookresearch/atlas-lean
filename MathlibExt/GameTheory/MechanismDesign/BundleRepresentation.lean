/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleMinded
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.List

@[expose] public section

/-! # Representing a market: explicit tables versus single-minded descriptions

Goods form a finite type `α`; a bundle is a `Finset α`. Two representations of one bidder's
valuation are compared (Nisan et al., *Algorithmic Game Theory*, 2007, §11.1, §11.5.1,
Exercise 11.2).

* An *explicit valuation table* lists one value per bundle: `2 ^ |α|` entries
  (`Fintype.card_finset`), of which `2 ^ |α| - 1` are for nonempty bundles
  (`card_nonempty_bundles`).
* A *single-minded* type is a nonempty request `T` and a scalar `v`; its table is
  `SingleMinded.value T v`. The type is described by `|α|` membership bits and the scalar
  (`bundleBits`), and the table is recovered from that code (`value_eq_ofBits`), so this
  representation does not list `2 ^ |α|` entries.

Finiteness of the goods does not make the type space finite or countable: with an uncountable
scalar domain (a continuum of bid values) there are uncountably many single-minded types
(`not_countable_types`), e.g. scalars that are infinite bit streams
(`not_countable_types_bitStream`), so no injective finite binary encoding of all of them exists
(`not_exists_injective_list_bool`), while there are only `2 ^ |α|` bundles.
-/

namespace MathlibExt.GameTheory.MechanismDesign.BundleRepresentation

open SingleMinded

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The nonempty bundles number `2 ^ |α| - 1`. -/
theorem card_nonempty_bundles :
    (Finset.univ.filter fun S : Finset α => S.Nonempty).card = 2 ^ Fintype.card α - 1 := by
  classical
  have h : (Finset.univ.filter fun S : Finset α => S.Nonempty) = Finset.univ.erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]

/-- The membership bits of a bundle, one per good. -/
def bundleBits (S : Finset α) : α → Bool := fun i => decide (i ∈ S)

/-- The bundle named by membership bits. -/
def bitsBundle (b : α → Bool) : Finset α := Finset.univ.filter fun i => b i = true

@[simp] theorem bitsBundle_bundleBits (S : Finset α) : bitsBundle (bundleBits S) = S := by
  ext i
  simp [bitsBundle, bundleBits]

omit [Fintype α] in
theorem bundleBits_injective : Function.Injective (bundleBits (α := α)) :=
  fun S S' h => Finset.ext fun i => by simpa [bundleBits] using congrFun h i

/-- The table of a single-minded type is computed from its membership bits and its scalar. -/
theorem value_eq_ofBits (T : Finset α) (v : ℝ) :
    value T v = fun A => if bitsBundle (bundleBits T) ⊆ A then v else 0 := by
  funext A
  simp [value]

omit [Fintype α] [DecidableEq α] in
/-- Infinite bit streams are uncountable (Cantor's diagonal argument). -/
theorem not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro _
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k => !(f k k)
  have := congrFun hn n
  cases h : f n n <;> simp [h] at this

omit [Fintype α] [DecidableEq α] in
/-- With at least one good, an uncountable scalar domain gives uncountably many single-minded
types. -/
theorem not_countable_types {V : Type*} [Nonempty α] [Uncountable V] :
    ¬ Countable {p : Finset α × V // p.1.Nonempty} := by
  intro _
  obtain ⟨a⟩ := ‹Nonempty α›
  let f : V → {p : Finset α × V // p.1.Nonempty} :=
    fun x => ⟨({a}, x), Finset.singleton_nonempty a⟩
  have hf : Function.Injective f := fun x y h => congrArg (fun p => p.1.2) h
  exact not_countable (α := V) hf.countable

omit [Fintype α] [DecidableEq α] in
/-- Single-minded types with bit-stream scalars are uncountable. -/
theorem not_countable_types_bitStream [Nonempty α] :
    ¬ Countable {p : Finset α × (ℕ → Bool) // p.1.Nonempty} :=
  have : Uncountable (ℕ → Bool) := ⟨not_countable_nat_bool⟩
  not_countable_types

omit [Fintype α] [DecidableEq α] in
/-- Over an uncountable scalar domain, no injective finite binary encoding of all single-minded
types exists. -/
theorem not_exists_injective_list_bool {V : Type*} [Nonempty α] [Uncountable V] :
    ¬ ∃ enc : {p : Finset α × V // p.1.Nonempty} → List Bool, Function.Injective enc :=
  fun ⟨_, h⟩ => not_countable_types h.countable

end MathlibExt.GameTheory.MechanismDesign.BundleRepresentation
