/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.GreedyMinima

/-!
# Greedy minima are the successive minima

Let `Y` be a real `g × g` matrix with quadratic form `Q(x) = ᵗx Y x`, and `v₁, …, v_g` greedy
successive minima vectors of `Q` on `ℤ^g` (`Matrix.IsGreedyMinima`): each `v_k` minimizes `Q`
over the integral vectors outside `span_ℝ(v₁, …, v_{k-1})`. With `λ_k = Q(v_k)`:

* `Matrix.IsGreedyMinima.isLeast_linearIndependent`: `λ_k` is the least `c` such that
  `{y ∈ ℤ^g : Q(y) ≤ c}` contains `k` linearly independent vectors. When `Y` is positive
  definite, this least threshold is the square of the `k`-th successive minimum of `ℤ^g` for the
  norm `x ↦ √(Q(x))`, as in O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv
  University, Fall 2004, Lecture 1, §3, Definition 7, p. 5;
* `Matrix.IsGreedyMinima.quadForm_eq`: so the `λ_k` do not depend on the greedy family;
* `Matrix.PosDef.successiveMinima_properties`: for `Y` positive definite, the existence of a
  greedy family and all its properties together.

The family is indexed by `Fin g`, so `v k`, for `k = 0, …, g - 1`, is `v_{k+1}` above, and
`k + 1` vectors are counted for it.
-/

public section

open Module

namespace Matrix

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

namespace IsGreedyMinima

variable {v : Fin g → Fin g → ℤ}

/-- Among `k + 1` linearly independent vectors of `ℝ^g`, one lies outside the span of the greedy
vectors `v i`, `i < k`, which has dimension at most `k`. -/
private theorem exists_notMem_span {k : Fin g} {w : Fin (k.val + 1) → Fin g → ℝ}
    (hw : LinearIndependent ℝ w) :
    ∃ i, w i ∉ Submodule.span ℝ ((fun i ↦ (Int.cast ∘ v i : Fin g → ℝ)) '' Set.Iio k) := by
  by_contra! h
  have hle : Submodule.span ℝ (Set.range w) ≤
      Submodule.span ℝ ((fun i ↦ (Int.cast ∘ v i : Fin g → ℝ)) '' Set.Iio k) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hw, Set.image_eq_range] at h1
  have h2 := finrank_range_le_card (R := ℝ)
    (fun i : Set.Iio k ↦ (Int.cast ∘ v i : Fin g → ℝ))
  simp only [Set.finrank, Fintype.card_fin, Fintype.card_Iio, Fin.card_Iio] at h1 h2
  omega

/-- **Greedy minima are the successive minima.** Let `Y` be a real `g × g` matrix,
`Q(x) = ᵗx Y x`, and `v` greedy successive minima vectors of `Q` on `ℤ^g`
(`Matrix.IsGreedyMinima`). Then `λ_k = Q(v_k)` is the least `c` such that
`{y ∈ ℤ^g : Q(y) ≤ c}` contains `k` linearly independent vectors; in the zero-based indexing by
`Fin g`, `Q(v k)` is the least `c` for which there are `k + 1` integral vectors, linearly
independent over `ℝ`, with `Q ≤ c`.

The vectors `v i`, `i ≤ k`, are linearly independent with `Q(v i) ≤ Q(v k)`. Conversely, `k + 1`
linearly independent integral vectors do not all lie in the span of the `v i`, `i < k`, of
dimension at most `k`, and one outside it has `Q(v k) ≤ Q` by the minimality of `v k`.

When `Y` is positive definite, this least threshold is the square of the corresponding
successive minimum for the norm `x ↦ √(Q(x))`. No positive definiteness is assumed here, and
then `√Q` need not be a norm: for `g = 1` and `Y = 0`, the least threshold is `0`.

Source: O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004,
Lecture 1, §3, Definition 7, p. 5 (the successive minima
`λ_i(Λ) = inf {r | dim(span(Λ ∩ B(0, r))) ≥ i}` for a norm ball `B(0, r)`; for positive definite
`Y`, `Λ = ℤ^g` and the norm `√Q`, they are the square roots of the least thresholds). -/
theorem isLeast_linearIndependent (hv : IsGreedyMinima Y v) (k : Fin g) :
    IsLeast {c : ℝ | ∃ w : Fin (k.val + 1) → Fin g → ℤ,
        LinearIndependent ℝ (fun i ↦ (Int.cast ∘ w i : Fin g → ℝ)) ∧
        ∀ i, (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) ≤ c}
      ((Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k)) := by
  refine ⟨⟨fun i ↦ v (Fin.castLE k.isLt i), ?_, fun i ↦ hv.monotone ?_⟩, ?_⟩
  · exact hv.linearIndependent.comp _ (Fin.castLE_injective _)
  · rw [Fin.le_def, Fin.val_castLE]
    exact Nat.lt_succ_iff.mp i.isLt
  · rintro c ⟨w, hw, hwc⟩
    obtain ⟨i, hi⟩ := exists_notMem_span (v := v) hw
    exact (hv.le_of_notMem_span k (w i) hi).trans (hwc i)

/-- **The successive minima do not depend on the greedy family**: two greedy families `v`, `v'`
of the same matrix have `Q(v'_k) = Q(v_k)` for every `k`, as both are the least `c` of
`Matrix.IsGreedyMinima.isLeast_linearIndependent`. -/
theorem quadForm_eq (hv : IsGreedyMinima Y v) {v' : Fin g → Fin g → ℤ}
    (hv' : IsGreedyMinima Y v') (k : Fin g) :
    (Int.cast ∘ v' k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v' k) =
      (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k) :=
  (hv'.isLeast_linearIndependent k).unique (hv.isLeast_linearIndependent k)

end IsGreedyMinima

/-- **Successive minima of a positive definite form on the integral lattice.** Let `Y` be a
positive definite real symmetric `g × g` matrix and `Q(x) = ᵗx Y x`. There are linearly
independent `v₁, …, v_g ∈ ℤ^g` such that each `v_k` minimizes `Q` over the integral vectors
outside `span_ℝ(v₁, …, v_{k-1})` (`Matrix.IsGreedyMinima`), and, with `λ_k = Q(v_k)`:

1. `0 < λ₁ ≤ λ₂ ≤ ⋯ ≤ λ_g` (every `λ_k` is positive);
2. for `0 ≤ k < g`, every `y ∈ ℤ^g` outside `span_ℝ(v₁, …, v_k)` has `Q(y) ≥ λ_{k+1}`;
3. `λ_k` is the least `λ` such that `{y ∈ ℤ^g : Q(y) ≤ λ}` contains `k` linearly independent
   vectors; so the `λ_k`, the successive minima of `Q` on `ℤ^g`, do not depend on the choice of
   the `v_k`, and, for `g ≥ 1`, `λ₁ = min {Q(y) : y ∈ ℤ^g, y ≠ 0}`.

In the zero-based indexing by `Fin g`, `v k` is `v_{k+1}`: item 2 reads `Q(v k) ≤ Q(y)` for `y`
outside the span of the `v i`, `i < k`, and item 3 counts `k + 1` vectors for `v k`.

Source: O. Regev, *Lattices in computer science*, lecture notes, Tel Aviv University, Fall 2004,
Lecture 1, §3, Definition 7, p. 5 (successive minima), and Claim 7, p. 6 (they are attained). -/
theorem PosDef.successiveMinima_properties (hY : Y.PosDef) :
    ∃ v : Fin g → Fin g → ℤ, IsGreedyMinima Y v ∧
      LinearIndependent ℝ (fun i ↦ (Int.cast ∘ v i : Fin g → ℝ)) ∧
      (∀ k, 0 < (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k)) ∧
      Monotone (fun k ↦ (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k)) ∧
      (∀ (k : Fin g) (y : Fin g → ℤ), (Int.cast ∘ y : Fin g → ℝ) ∉
          Submodule.span ℝ ((fun i ↦ (Int.cast ∘ v i : Fin g → ℝ)) '' Set.Iio k) →
        (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k) ≤
          (Int.cast ∘ y : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ y)) ∧
      (∀ k : Fin g, IsLeast {c : ℝ | ∃ w : Fin (k.val + 1) → Fin g → ℤ,
          LinearIndependent ℝ (fun i ↦ (Int.cast ∘ w i : Fin g → ℝ)) ∧
          ∀ i, (Int.cast ∘ w i : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ w i) ≤ c}
        ((Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k))) ∧
      (∀ v' : Fin g → Fin g → ℤ, IsGreedyMinima Y v' → ∀ k,
        (Int.cast ∘ v' k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v' k) =
          (Int.cast ∘ v k : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v k)) ∧
      (∀ hg : 0 < g, IsLeast {q | ∃ y : Fin g → ℤ, y ≠ 0 ∧
          (Int.cast ∘ y : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ y) = q}
        ((Int.cast ∘ v ⟨0, hg⟩ : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ v ⟨0, hg⟩))) := by
  obtain ⟨v, hv⟩ := exists_isGreedyMinima hY
  exact ⟨v, hv, hv.linearIndependent, hv.pos hY, hv.monotone, hv.le_of_notMem_span,
    hv.isLeast_linearIndependent, fun _ hv' ↦ hv.quadForm_eq hv', hv.isLeast⟩

end Matrix
