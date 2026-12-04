/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.MetricSpace.Dissimilarity
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat

/-!
# Packing numbers of a dissimilarity

For a dissimilarity `ℓ` on a type `X`, a set `A ⊆ X` and `ε > 0`, the `ε`-packing number
`N(A, ℓ, ε)` of `A` is the largest integer `m ≥ 0` for which there are points `x₁, …, x_m` whose
open balls `ℓ.ball xⱼ ε` are pairwise disjoint and contained in `A`, when such a largest integer
exists. The analysis of the HOO algorithm for `X`-armed bandits bounds the number of
near-optimal regions of a tree of coverings with packing numbers.

## Main definitions

* `Dissimilarity.IsPacking ℓ A ε x`: the family `x : Fin m → X` has pairwise disjoint open balls of
  radius `ε`, each contained in `A`.
* `Dissimilarity.IsPackingNumber ℓ A ε m`: `m` is the largest `m` with such a family.

## Main statements

* `Dissimilarity.IsPacking.injective`: for `ε > 0`, the points of a packing are distinct.
* `Dissimilarity.IsPacking.card_le`: for `ε > 0` and a finite type, a packing has at most as many
  points as the type.
* `Dissimilarity.exists_isPackingNumber_of_finite`: on a finite type, the packing number exists
  for every `ε > 0`.
* `Dissimilarity.exists_isPackingNumber_le`: if `A ⊆ B`, `ε' ≤ ε` and `N(B, ℓ, ε')` exists, then
  `N(A, ℓ, ε)` exists and is at most `N(B, ℓ, ε')`.
* `Dissimilarity.not_isPackingNumber_of_nonpos`: for `ε ≤ 0` on a nonempty type, the balls are
  empty, every `m` has a packing, and there is no packing number.

## Implementation notes

Mathlib's `Metric.packingNumber` is the supremum in `ℕ∞` of the cardinalities of the
`ε`-separated subsets of `A` in a pseudo-extended-metric space; it may be `⊤`, and it need not be
attained. The packing number here is for a dissimilarity, which need not be symmetric or satisfy
the triangle inequality, and counts open balls contained in `A`, as the source does; it is a
predicate on `m` (`IsGreatest`), as the largest `m` need not exist.

## References

* S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine
  Learning Research 12 (2011), 1655–1695, Section 4.2, Definition 4, and the proof of Theorem 6
  (Appendix A.1).
-/

@[expose] public section

open Set Function

namespace Dissimilarity

variable {X : Type*} (ℓ : Dissimilarity X)

/- A packing of `A` with open balls of radius `ε`: a family `x : Fin m → X` of points whose open
balls `ℓ.ball (x j) ε` are pairwise disjoint and contained in `A`. -/
def IsPacking (A : Set X) (ε : ℝ) {m : ℕ} (x : Fin m → X) : Prop :=
  Pairwise (Disjoint on fun j ↦ ℓ.ball (x j) ε) ∧ ∀ j, ℓ.ball (x j) ε ⊆ A

/-- **Packing number.** For a dissimilarity `ℓ` on `X`, a set `A ⊆ X` and `ε > 0`: when there is a
largest integer `m ≥ 0` for which there are points `x₁, …, x_m` of `X` whose open balls
`ℓ.ball xⱼ ε` are pairwise disjoint and contained in `A`, the `ε`-packing number `N(A, ℓ, ε)` is
that integer, the size of a largest packing of `A` with disjoint open balls of radius `ε`;
otherwise it is not defined. `IsPackingNumber ℓ A ε m`: such a largest integer exists and is `m`,
the families of points being the `x : Fin m → X` with `IsPacking ℓ A ε x`.

The packing number is defined for `ε > 0`; this definition is stated for every `ε : ℝ`, as an
extension. -/
def IsPackingNumber (A : Set X) (ε : ℝ) (m : ℕ) : Prop :=
  IsGreatest {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x} m

variable {ℓ}

theorem IsPacking.injective {A : Set X} {ε : ℝ} (hε : 0 < ε) {m : ℕ} {x : Fin m → X}
    (hx : ℓ.IsPacking A ε x) : Function.Injective x := by
  intro j k hjk
  by_contra hne
  have hk : x j ∈ ℓ.ball (x k) ε := hjk ▸ ℓ.mem_ball_self hε
  exact Set.disjoint_left.1 (hx.1 hne) (ℓ.mem_ball_self hε) hk

theorem IsPacking.card_le [Fintype X] {A : Set X} {ε : ℝ} (hε : 0 < ε) {m : ℕ} {x : Fin m → X}
    (hx : ℓ.IsPacking A ε x) : m ≤ Fintype.card X := by
  simpa using Fintype.card_le_of_injective x (hx.injective hε)

theorem isPacking_zero (A : Set X) (ε : ℝ) (x : Fin 0 → X) : ℓ.IsPacking A ε x :=
  ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩

theorem exists_isPackingNumber_of_finite [Finite X] (A : Set X) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ℓ.IsPackingNumber A ε m := by
  have := Fintype.ofFinite X
  have hne : {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x}.Nonempty :=
    ⟨0, Fin.elim0, isPacking_zero A ε _⟩
  have hbdd : BddAbove {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x} :=
    ⟨Fintype.card X, fun _ ⟨_, hx⟩ ↦ hx.card_le hε⟩
  exact ⟨sSup _, Nat.sSup_mem hne hbdd, fun _ hm ↦ le_csSup hbdd hm⟩

theorem IsPacking.mono {A B : Set X} {ε ε' : ℝ} {m : ℕ} {x : Fin m → X}
    (hx : ℓ.IsPacking A ε x) (hAB : A ⊆ B) (hε : ε' ≤ ε) : ℓ.IsPacking B ε' x := by
  have hball : ∀ j, ℓ.ball (x j) ε' ⊆ ℓ.ball (x j) ε := fun j y hy ↦
    (ℓ.mem_ball.1 hy).trans_le hε
  exact ⟨fun j k hjk ↦ (hx.1 hjk).mono (hball j) (hball k), fun j ↦ (hball j).trans
    ((hx.2 j).trans hAB)⟩

/-- **Monotonicity of packing numbers.** For a dissimilarity `ℓ` on `X`, a set `A ⊆ X` and
`0 < ε' ≤ ε`: if the packing number `N(X, ℓ, ε')` is defined, then `N(A, ℓ, ε)` is defined and
`N(A, ℓ, ε) ≤ N(X, ℓ, ε')`. In Lean: if `ℓ.IsPackingNumber univ ε' N`, then
`ℓ.IsPackingNumber A ε m` for some `m ≤ N`.

The statement is made for `0 < ε'` and the whole of `X`; it holds for every `ε' ≤ ε` and with
`X` replaced by any set `B ⊇ A`, as an extension. -/
theorem exists_isPackingNumber_le {A B : Set X} {ε ε' : ℝ} {N : ℕ} (hAB : A ⊆ B) (hε : ε' ≤ ε)
    (hN : ℓ.IsPackingNumber B ε' N) : ∃ m, ℓ.IsPackingNumber A ε m ∧ m ≤ N := by
  have hne : {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x}.Nonempty :=
    ⟨0, Fin.elim0, isPacking_zero A ε _⟩
  have hle : ∀ m ∈ {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x}, m ≤ N :=
    fun _ ⟨x, hx⟩ ↦ hN.2 ⟨x, hx.mono hAB hε⟩
  have hbdd : BddAbove {m | ∃ x : Fin m → X, ℓ.IsPacking A ε x} := ⟨N, hle⟩
  exact ⟨sSup _, ⟨Nat.sSup_mem hne hbdd, fun _ hm ↦ le_csSup hbdd hm⟩, csSup_le hne hle⟩

theorem isPacking_of_nonpos (A : Set X) {ε : ℝ} (hε : ε ≤ 0) {m : ℕ} (x : Fin m → X) :
    ℓ.IsPacking A ε x := by
  have hempty : ∀ j, ℓ.ball (x j) ε = ∅ := fun j ↦ ℓ.ball_eq_empty.2 hε
  refine ⟨fun j k _ ↦ ?_, fun j ↦ ?_⟩
  · simp only [onFun, hempty]
    exact disjoint_bot_left
  · simp only [hempty, empty_subset]

theorem not_isPackingNumber_of_nonpos [Nonempty X] (A : Set X) {ε : ℝ} (hε : ε ≤ 0) (m : ℕ) :
    ¬ ℓ.IsPackingNumber A ε m := fun h ↦
  Nat.lt_irrefl m (h.2 ⟨fun _ ↦ Classical.arbitrary X, isPacking_of_nonpos A hε _⟩)

end Dissimilarity
