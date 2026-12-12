/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Tree
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Words
import Mathlib.Tactic.Group

/-!
# The element attached to a finite binary tree

Given six elements `g : ThompsonV.Gens G` of a group `G`, we attach to every finite binary tree
`T` an element `ThompsonV.Phi0 g T` of `G`. In Thompson's group `V` it is the element that maps
the `i`-th leaf cone of the right vine with as many leaves as `T` to the `i`-th leaf cone of `T`.

The element is defined by contracting carets: `Phi0 g leaf = 1`, and if `T = S.split i` then
`Phi0 g T = Phi0 g S * g.E S.size i`, for a chosen such pair `(S, i)`. When the elements `g.x n`
satisfy the relations `x j x n x j⁻¹ = x (n + 1)` for `j < n` (the relations of Thompson's
group `F`), the identity holds for every such pair (`ThompsonV.Phi0_split`): two different
carets of `T` are disjoint, contracting them in either order gives the same tree, and the two
resulting products agree by the relations of `F`.

## Main results

* `ThompsonV.Phi0_leaf`: `Phi0 g leaf = 1`.
* `ThompsonV.Phi0_split`: `Phi0 g (T.split i) = Phi0 g T * g.E T.size i`.
* `ThompsonV.Phi0_vine`: `Phi0 g` is trivial on right vines.
-/

@[expose] public section

namespace ThompsonV

open PrefixTree

variable {G : Type*} [Group G]

open scoped Classical in
/-- The element of `G` attached to a finite binary tree by contracting carets one at a time:
`Phi0 g leaf = 1`, and if `T` arises from a tree `S` by splitting its `i`-th leaf, then
`Phi0 g T = Phi0 g S * g.E S.size i` for a chosen such pair `(S, i)`. Under the relations of
Thompson's group `F` the value does not depend on the choice (`ThompsonV.Phi0_split`). -/
noncomputable def Phi0 (g : Gens G) (T : PrefixTree) : G :=
  if h : ∃ p : PrefixTree × ℕ, p.2 < p.1.size ∧ p.1.split p.2 = T then
    Phi0 g h.choose.1 * g.E h.choose.1.size h.choose.2
  else 1
termination_by T.size
decreasing_by
  obtain ⟨h1, h2⟩ := h.choose_spec
  have := size_split h1
  rw [h2] at this
  omega

variable (g : Gens G)

/-- Unfolding `Phi0` at a tree that arises from another tree by splitting a leaf: the value is
computed from some such splitting. -/
private theorem exists_Phi0_eq {T : PrefixTree}
    (h : ∃ p : PrefixTree × ℕ, p.2 < p.1.size ∧ p.1.split p.2 = T) :
    ∃ S j, j < S.size ∧ S.split j = T ∧ Phi0 g T = Phi0 g S * g.E S.size j := by
  refine ⟨h.choose.1, h.choose.2, h.choose_spec.1, h.choose_spec.2, ?_⟩
  rw [Phi0, dite_eq_left h]

/-- The element attached to the tree with one leaf is trivial. -/
theorem Phi0_leaf : Phi0 g .leaf = 1 := by
  rw [Phi0, dite_eq_right ?_]
  rintro ⟨⟨S, i⟩, hi, h⟩
  exact split_ne_leaf hi h

/-- The element attached to a right vine is trivial. -/
theorem Phi0_vine (c : ℕ) : Phi0 g (PrefixTree.vine c) = 1 := by
  induction c with
  | zero => exact Phi0_leaf g
  | succ c ih =>
    obtain ⟨S, j, hj, hS, he⟩ :=
      exists_Phi0_eq g ⟨(vine c, c), by simp, split_vine_last c⟩
    obtain ⟨rfl, rfl⟩ := eq_vine_of_split_eq hS hj
    rw [he, ih, size_vine, Gens.E, ite_eq_right (by omega), one_mul]

/-- Contracting two disjoint carets in either order: the identity
`E k j * E (k + 1) i = E k i * E (k + 1) (j + 1)` for `i < j < k`, which follows from the
relations of Thompson's group `F`. -/
private theorem E_comm (hF : ∀ j n, j < n → g.x j * g.x n * (g.x j)⁻¹ = g.x (n + 1))
    {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    g.E k j * g.E (k + 1) i = g.E k i * g.E (k + 1) (j + 1) := by
  unfold Gens.E
  by_cases hk : j + 2 ≤ k
  · simp only [hk, show i + 2 ≤ k + 1 by omega, show i + 2 ≤ k by omega,
      show j + 1 + 2 ≤ k + 1 by omega, ↓reduceIte, ← hF i j hij]
    group
  · simp only [hk, show i + 2 ≤ k + 1 by omega, show i + 2 ≤ k by omega,
      show ¬j + 1 + 2 ≤ k + 1 by omega, ↓reduceIte, one_mul, mul_one]

variable {g}

private theorem Phi0_split_aux (hF : ∀ j n, j < n → g.x j * g.x n * (g.x j)⁻¹ = g.x (n + 1))
    (n : ℕ) : ∀ (T : PrefixTree) (i : ℕ), T.size = n → i < T.size →
      Phi0 g (T.split i) = Phi0 g T * g.E T.size i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T i hn hi
  obtain ⟨S, j, hj, hS, he⟩ := exists_Phi0_eq g ⟨(T, i), hi, rfl⟩
  rw [he]
  rcases lt_trichotomy j i with hji | rfl | hij
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨hlt, R, hjR, hiR, rfl, rfl⟩ := split_eq_split_succ hS hj hi (by omega)
    rw [size_split hjR] at hn
    rw [ih R.size (by omega) R i rfl hiR, ih R.size (by omega) R j rfl hjR, size_split hiR,
      size_split hjR, mul_assoc, mul_assoc, E_comm g hF hlt hiR]
  · rw [split_inj hS hj hi]
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hlt, R, hiR, hjR, rfl, rfl⟩ := split_eq_split_succ hS.symm hi hj (by omega)
    rw [size_split hjR] at hn
    rw [ih R.size (by omega) R i rfl hiR, ih R.size (by omega) R j rfl hjR, size_split hiR,
      size_split hjR, mul_assoc, mul_assoc, E_comm g hF hlt hjR]

/-- Splitting the `i`-th leaf of a tree `T` multiplies the attached element on the right by
`g.E T.size i`, provided the elements `g.x n` satisfy the relations
`x j x n x j⁻¹ = x (n + 1)` for `j < n`. -/
theorem Phi0_split (hF : ∀ j n, j < n → g.x j * g.x n * (g.x j)⁻¹ = g.x (n + 1))
    (T : PrefixTree) (i : ℕ) (hi : i < T.size) : Phi0 g (T.split i) = Phi0 g T * g.E T.size i :=
  Phi0_split_aux hF T.size T i rfl hi

end ThompsonV
