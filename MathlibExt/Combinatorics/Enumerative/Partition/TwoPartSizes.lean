/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Prod.Lex.Basic

/-!
# A congruence for partitions with exactly two part sizes

The proof is adapted from the repository's formalization of Sittinon Jirattikansakul,
Teeradej Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, and Kirati Sriamorn,
*Congruences via Partitions with Exactly Two Part Sizes* (2026),
[arXiv:2604.25394v1](https://arxiv.org/abs/2604.25394v1).

The double count sorts pairs of rectangles and counts tagged transpositions by their fibers.
Different column counts encode partitions with two distinct part sizes. The other contributions
come from square rectangles, equal column counts, and transpose pairs.
-/

open scoped BigOperators

namespace Nat.Partition

/-! ## Rectangle diagrams -/

/-- The Mathlib lexicographic order on rectangle dimensions. -/
private abbrev leProd (X Y : ℕ × ℕ) : Prop :=
  toLex X ≤ toLex Y

/-- Sort two rectangles into canonical (nondecreasing) order. -/
private def sort2 (X Y : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if leProd X Y then (X, Y) else (Y, X)

private theorem sort2_sorted (X Y : ℕ × ℕ) : leProd (sort2 X Y).1 (sort2 X Y).2 := by
  unfold sort2
  split
  · assumption
  · exact (le_total (toLex X) (toLex Y)).resolve_left ‹_›

private theorem sort2_symm (X Y : ℕ × ℕ) : sort2 X Y = sort2 Y X := by
  unfold sort2
  by_cases h : leProd X Y
  · by_cases h2 : leProd Y X
    · have e : X = Y := congrArg ofLex (le_antisymm h h2)
      subst e
      rfl
    · simp [h, h2]
  · have h2 : leProd Y X := (le_total (toLex X) (toLex Y)).resolve_left h
    simp [h, h2]

private theorem sort2_eq_of_leProd {X Y : ℕ × ℕ} (h : leProd X Y) :
    sort2 X Y = (X, Y) := by
  unfold sort2
  simp [h]

private theorem sort2_eq_swap_of_not_leProd {X Y : ℕ × ℕ} (h : ¬ leProd X Y) :
    sort2 X Y = (Y, X) := by
  unfold sort2
  simp [h]

/-- All rectangle pairs with coordinates `< N+1` (finite search space). -/
private def allPairs (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))) ×ˢ
    ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)))

/-- Tuples for `ν₂(N)`: `((n₁, n₂), (k₁, k₂))` with `n₁ > n₂ ≥ 1`,
`kᵢ ≥ 1`, `k₁n₁ + k₂n₂ = N`. -/
private def nu2Finset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (allPairs N).filter fun ((n1, n2), (k1, k2)) =>
    1 ≤ n2 ∧ n2 < n1 ∧ 1 ≤ k1 ∧ 1 ≤ k2 ∧ k1 * n1 + k2 * n2 = N

/-- `ν₂(N)`: partitions of N with exactly two part sizes. -/
private def nu2 (N : ℕ) : ℕ := (nu2Finset N).card

/-- Sifted index set for `S(N)`. -/
private def Kidx (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.sqrt N)).filter (fun k => k ^ 2 < N)

/-- `S(N)`: the sifted divisor sum `∑_{1 ≤ k < √N} σ₀(N − k²)`. -/
private def S (N : ℕ) : ℕ :=
  ∑ k ∈ Kidx N, ArithmeticFunction.sigma 0 (N - k ^ 2)

/-- Diagrams: sorted positive-dimension rectangle pairs with `N` cells. -/
private def diagrams (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (allPairs N).filter fun ((r1, c1), (r2, c2)) =>
    leProd (r1, c1) (r2, c2) ∧ 1 ≤ r1 ∧ 1 ≤ c1 ∧ 1 ≤ r2 ∧ 1 ≤ c2 ∧
      r1 * c1 + r2 * c2 = N

/-- Canonical pairs: diagrams with rows ≤ columns on both sides. -/
private def canon (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagrams N).filter fun ((r1, c1), (r2, c2)) => r1 ≤ c1 ∧ r2 ≤ c2

/-- Gluing: transpose sides per `(a, b)` and re-sort. -/
private def glue (c : (ℕ × ℕ) × (ℕ × ℕ)) (a b : Bool) : (ℕ × ℕ) × (ℕ × ℕ) :=
  sort2 (if a then c.1.swap else c.1) (if b then c.2.swap else c.2)

/-- Tagged gluings: canonical pairs × transposition choices. -/
private def ATagged (N : ℕ) : Finset (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  (canon N) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool))

/-- The diagram produced by a tagged gluing. -/
private def diagOf : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) → (ℕ × ℕ) × (ℕ × ℕ) :=
  fun t => glue t.1 t.2.1 t.2.2

/-- `B`: diagrams whose rectangles have different column counts. -/
private def Bset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagrams N).filter fun ((_, c1), (_, c2)) => c1 ≠ c2

/-- `C`: diagrams where a rectangle is a square. -/
private def Cset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagrams N).filter fun ((r1, c1), (r2, c2)) => r1 = c1 ∨ r2 = c2

/-- `D`: diagrams whose rectangles share the column count. -/
private def Dset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagrams N).filter fun ((_, c1), (_, c2)) => c1 = c2

/-- `E`: diagrams with `X = Yᵀ`. -/
private def Eset (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagrams N).filter fun (X, Y) => X = Y.swap

private theorem mem_diagrams {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ diagrams N ↔
      leProd X Y ∧ 1 ≤ X.1 ∧ 1 ≤ X.2 ∧ 1 ≤ Y.1 ∧ 1 ≤ Y.2 ∧
        X.1 * X.2 + Y.1 * Y.2 = N ∧ X.1 < N + 1 ∧ X.2 < N + 1 ∧
        Y.1 < N + 1 ∧ Y.2 < N + 1 := by
  unfold diagrams allPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only
  tauto

private theorem mem_canon {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ canon N ↔ (X, Y) ∈ diagrams N ∧ X.1 ≤ X.2 ∧ Y.1 ≤ Y.2 := by
  unfold canon
  simp only [Finset.mem_filter]

private theorem mem_Bset {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ Bset N ↔ (X, Y) ∈ diagrams N ∧ X.2 ≠ Y.2 := by
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  unfold Bset
  simp only [Finset.mem_filter]

private theorem mem_Cset {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ Cset N ↔
      (X, Y) ∈ diagrams N ∧ (X.1 = X.2 ∨ Y.1 = Y.2) := by
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  unfold Cset
  simp only [Finset.mem_filter]

private theorem mem_Dset {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ Dset N ↔ (X, Y) ∈ diagrams N ∧ X.2 = Y.2 := by
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  unfold Dset
  simp only [Finset.mem_filter]

private theorem mem_Eset {N : ℕ} {X Y : ℕ × ℕ} :
    (X, Y) ∈ Eset N ↔ (X, Y) ∈ diagrams N ∧ X = Y.swap := by
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  unfold Eset
  simp only [Finset.mem_filter]

private theorem mem_nu2Finset {N : ℕ} {P Q : ℕ × ℕ} :
    (P, Q) ∈ nu2Finset N ↔
      1 ≤ P.2 ∧ P.2 < P.1 ∧ 1 ≤ Q.1 ∧ 1 ≤ Q.2 ∧ Q.1 * P.1 + Q.2 * P.2 = N ∧
        P.1 < N + 1 ∧ P.2 < N + 1 ∧ Q.1 < N + 1 ∧ Q.2 < N + 1 := by
  unfold nu2Finset allPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  obtain ⟨n1, n2⟩ := P
  obtain ⟨k1, k2⟩ := Q
  simp only
  tauto

private theorem diagOf_mem {N : ℕ} {t : ((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool}
    (ht : t ∈ ATagged N) : diagOf t ∈ diagrams N := by
  cases t with
  | mk p bc =>
    cases p with
    | mk X Y =>
      cases bc with
      | mk a b =>
        unfold ATagged diagOf glue at *
        simp only [Finset.mem_product, Finset.mem_univ, true_and] at ht
        simp only at ht ⊢
        rw [mem_canon] at ht
        obtain ⟨hmem, -, -⟩ := ht
        rw [mem_diagrams] at hmem ⊢
        have h10 := hmem.1
        have hsort := h10.1
        have h1x := h10.2.1
        have h2x := h10.2.2.1
        have h1y := h10.2.2.2.1
        have h2y := h10.2.2.2.2.1
        have hcells := h10.2.2.2.2.2.1
        have b1x := h10.2.2.2.2.2.2.1
        have b2x := h10.2.2.2.2.2.2.2.1
        have b1y := h10.2.2.2.2.2.2.2.2.1
        have b2y := h10.2.2.2.2.2.2.2.2.2
        have e1 : X.1 * X.2 + Y.1 * Y.2 = N := hcells
        have e2 : X.2 * X.1 + Y.1 * Y.2 = N := by
          rw [Nat.mul_comm X.2 X.1]; exact hcells
        have e3 : X.1 * X.2 + Y.2 * Y.1 = N := by
          rw [Nat.mul_comm Y.2 Y.1]; exact hcells
        have e4 : X.2 * X.1 + Y.2 * Y.1 = N := by
          rw [Nat.mul_comm X.2 X.1, Nat.mul_comm Y.2 Y.1]; exact hcells
        cases a <;> cases b <;>
          refine ⟨sort2_sorted _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          unfold sort2 <;> simp <;> split <;> simp <;> omega

private theorem card_ATagged (N : ℕ) : (ATagged N).card = 4 * (canon N).card := by
  unfold ATagged
  rw [Finset.card_product, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_bool]
  ring

/-! ## Multiplicities of tagged gluings -/

/-- Fiber of a diagram: tagged gluings producing it. -/
private def fiber (N : ℕ) (δ : (ℕ × ℕ) × (ℕ × ℕ)) :
    Finset (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  (ATagged N).filter fun t => diagOf t = δ

/-- Canonicalize one side: transpose iff rows exceed columns. -/
private def canonSide (X : ℕ × ℕ) : ℕ × ℕ :=
  if X.1 ≤ X.2 then X else X.swap

private theorem canonSide_rows (X : ℕ × ℕ) :
    (canonSide X).1 ≤ (canonSide X).2 := by
  unfold canonSide
  split <;> simp_all
  omega

private theorem canonSide_cells (X : ℕ × ℕ) :
    (canonSide X).1 * (canonSide X).2 = X.1 * X.2 := by
  unfold canonSide
  split <;> simp_all [mul_comm]

private theorem canonSide_fst (X : ℕ × ℕ) :
    (canonSide X).1 = X.1 ∨ (canonSide X).1 = X.2 := by
  unfold canonSide
  split <;> simp_all

private theorem canonSide_snd (X : ℕ × ℕ) :
    (canonSide X).2 = X.1 ∨ (canonSide X).2 = X.2 := by
  unfold canonSide
  split <;> simp_all

/-- A canonicalized side is the original or its transpose. -/
private theorem canonSide_mem (X : ℕ × ℕ) :
    canonSide X = X ∨ canonSide X = X.swap := by
  unfold canonSide
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A canonical side is the identity on already-canonical rectangles. -/
private theorem canonSide_eq_self {X : ℕ × ℕ} (h : X.1 ≤ X.2) :
    canonSide X = X := by
  unfold canonSide
  rw [ite_eq_left h]

/-- The canonical element of `{X, Xᵀ}` is unique. -/
private theorem canonSide_eq_of_mem {U X : ℕ × ℕ}
    (hmem : U = X ∨ U = X.swap) (hcanon : U.1 ≤ U.2) :
    U = canonSide X := by
  unfold canonSide
  by_cases h : X.1 ≤ X.2
  · rw [ite_eq_left h]
    rcases hmem with rfl | hsw
    · rfl
    · have h2 : X.2 ≤ X.1 := by
        have := hsw ▸ hcanon
        simpa using this
      obtain ⟨a, b⟩ := X
      simp only at h h2 hsw ⊢
      have hab : a = b := by omega
      subst hab
      rw [hsw]
      rfl
  · rw [ite_eq_right h]
    rcases hmem with rfl | hsw
    · omega
    · exact hsw

/-- Un-transposing a canonicalized side recovers the original. -/
private theorem canonSide_untranspose (X : ℕ × ℕ) :
    (if decide (X.2 < X.1) then (canonSide X).swap else canonSide X) = X := by
  unfold canonSide
  by_cases h : X.1 ≤ X.2
  · have hd : decide (X.2 < X.1) = false := by
      rw [decide_eq_false]
      omega
    simp [h, hd]
  · have hd : decide (X.2 < X.1) = true := by
      rw [decide_eq_true]
      omega
    simp [h, hd]

/-- Canonicalization preserves squareness. -/
private theorem canonSide_square_iff (X : ℕ × ℕ) :
    (canonSide X).1 = (canonSide X).2 ↔ X.1 = X.2 := by
  rcases canonSide_mem X with h | h
  · rw [h]
  · rw [h]
    obtain ⟨a, b⟩ := X
    simp only
    exact eq_comm

/-- Canonicalizing a transpose gives the same rectangle. -/
private theorem canonSide_swap (X : ℕ × ℕ) :
    canonSide X.swap = canonSide X := by
  have h1 := canonSide_mem X.swap
  have h2 : (canonSide X.swap).1 ≤ (canonSide X.swap).2 := canonSide_rows X.swap
  have h3 : canonSide X.swap = X ∨ canonSide X.swap = X.swap := by
    rcases h1 with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [h])
  exact canonSide_eq_of_mem h3 h2

/-- A transposition flag is determined when the side is not a square. -/
private theorem flag_unique {U P : ℕ × ℕ} {a a' : Bool}
    (h1 : (if a then U.swap else U) = P)
    (h2 : (if a' then U.swap else U) = P)
    (hne : U ≠ U.swap) : a = a' := by
  cases a <;> cases a' <;> simp_all

/-- A sorted pair determines the pre-sort order. -/
private theorem sort2_eq_cases {P Q X Y : ℕ × ℕ}
    (h : sort2 P Q = (X, Y)) :
    (P = X ∧ Q = Y) ∨ (P = Y ∧ Q = X) := by
  unfold sort2 at h
  split at h
  · simp only [Prod.mk.injEq] at h
    exact Or.inl h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Or.inr ⟨h2, h1⟩

/-- Canonical preimage of a diagram under `diagOf`. -/
private def preimage (X Y : ℕ × ℕ) : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  ((sort2 (canonSide X) (canonSide Y)),
    (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
      else decide (Y.2 < Y.1)),
    (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
      else decide (X.2 < X.1)))

/-- The canonical preimage lies in the fiber. -/
private theorem preimage_mem {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) : preimage X Y ∈ fiber N (X, Y) := by
  unfold preimage fiber
  rw [Finset.mem_filter]
  rw [mem_diagrams] at hδ
  obtain ⟨hsort, h1x, h2x, h1y, h2y, hcells, b1x, b2x, b1y, b2y⟩ := hδ
  set X' := canonSide X with hX'
  set Y' := canonSide Y with hY'
  have rX := canonSide_rows X
  have rY := canonSide_rows Y
  have cX := canonSide_cells X
  have cY := canonSide_cells Y
  have fX1 := canonSide_fst X
  have fX2 := canonSide_snd X
  have fY1 := canonSide_fst Y
  have fY2 := canonSide_snd Y
  have hc : sort2 X' Y' ∈ canon N := by
    rw [mem_canon, mem_diagrams]
    refine ⟨⟨sort2_sorted _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      unfold sort2 <;> split <;> simp_all <;> omega
  refine ⟨?_, ?_⟩
  · simp only [ATagged, Finset.mem_product, Finset.mem_univ, and_true]
    exact hc
  · unfold diagOf glue
    by_cases hs : leProd X' Y'
    · rw [sort2_eq_of_leProd hs]
      change sort2 (if (if leProd X' Y' then decide (X.2 < X.1) else decide (Y.2 < Y.1))
          then X'.swap else X')
        (if (if leProd X' Y' then decide (Y.2 < Y.1) else decide (X.2 < X.1))
          then Y'.swap else Y') = (X, Y)
      have s1 : (if (if leProd X' Y' then decide (X.2 < X.1) else decide (Y.2 < Y.1))
          then X'.swap else X') = X := by
        rw [ite_eq_left hs]
        exact canonSide_untranspose X
      have s2 : (if (if leProd X' Y' then decide (Y.2 < Y.1) else decide (X.2 < X.1))
          then Y'.swap else Y') = Y := by
        rw [ite_eq_left hs]
        exact canonSide_untranspose Y
      rw [s1, s2]
      exact sort2_eq_of_leProd hsort
    · rw [sort2_eq_swap_of_not_leProd hs]
      change sort2 (if (if leProd X' Y' then decide (X.2 < X.1) else decide (Y.2 < Y.1))
          then Y'.swap else Y')
        (if (if leProd X' Y' then decide (Y.2 < Y.1) else decide (X.2 < X.1))
          then X'.swap else X') = (X, Y)
      have t1 : (if (if leProd X' Y' then decide (X.2 < X.1) else decide (Y.2 < Y.1))
          then Y'.swap else Y') = Y := by
        rw [ite_eq_right hs]
        exact canonSide_untranspose Y
      have t2 : (if (if leProd X' Y' then decide (Y.2 < Y.1) else decide (X.2 < X.1))
          then X'.swap else X') = X := by
        rw [ite_eq_right hs]
        exact canonSide_untranspose X
      rw [t1, t2, sort2_symm]
      exact sort2_eq_of_leProd hsort

/-- Both sides cannot be squares: `N` would be a sum of two squares. -/
private theorem not_both_square {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    ¬ (X.1 = X.2 ∧ Y.1 = Y.2) := by
  rw [mem_diagrams] at hδ
  obtain ⟨-, -, -, -, -, hcells, -, -, -, -⟩ := hδ
  rintro ⟨hsX, hsY⟩
  apply h2sq
  refine ⟨X.1, Y.1, ?_⟩
  rw [pow_two, pow_two]
  rw [← hsX, ← hsY] at hcells
  exact hcells

/-- A transpose pair cannot contain a square. -/
private theorem transpose_not_square {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    ¬ (X = Y.swap ∧ (X.1 = X.2 ∨ Y.1 = Y.2)) := by
  rw [mem_diagrams] at hδ
  obtain ⟨-, -, -, -, -, hcells, -, -, -, -⟩ := hδ
  rintro ⟨hT, hs⟩
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hs hcells
  have hT1 : r1 = c2 := congrArg Prod.fst hT
  have hT2 : c1 = r2 := congrArg Prod.snd hT
  rw [hT1, hT2] at hcells hs
  rcases hs with hsX | hsY
  · rw [hsX] at hcells
    exact h2sq ⟨r2, r2, by rw [pow_two]; exact hcells⟩
  · rw [← hsY] at hcells
    exact h2sq ⟨r2, r2, by rw [pow_two]; exact hcells⟩

/-- Every fiber element shares the canonical pair. -/
private theorem fiber_canon_eq {N : ℕ} {X Y : ℕ × ℕ}
    {t : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool)}
    (ht : t ∈ fiber N (X, Y)) :
    t.1 = sort2 (canonSide X) (canonSide Y) := by
  obtain ⟨⟨U, V⟩, a, b⟩ := t
  change (U, V) = _
  unfold fiber at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨htmem, hglue⟩ := ht
  unfold ATagged at htmem
  rw [Finset.mem_product] at htmem
  obtain ⟨hccan, -⟩ := htmem
  rw [mem_canon] at hccan
  obtain ⟨hcdiag, hUle, hVle⟩ := hccan
  rw [mem_diagrams] at hcdiag
  obtain ⟨hsort, -⟩ := hcdiag
  have hcases := sort2_eq_cases (P := (if a then U.swap else U))
    (Q := (if b then V.swap else V)) (X := X) (Y := Y) (by
    unfold diagOf glue at hglue
    exact hglue)
  have hUP : U = (if a then U.swap else U) ∨
      U = (if a then U.swap else U).swap := by
    by_cases ha : a = true
    · simp only [ha, ite_true]
      exact Or.inr rfl
    · rw [ite_eq_right ha]
      exact Or.inl rfl
  have hVQ : V = (if b then V.swap else V) ∨
      V = (if b then V.swap else V).swap := by
    by_cases hb : b = true
    · simp only [hb, ite_true]
      exact Or.inr rfl
    · rw [ite_eq_right hb]
      exact Or.inl rfl
  have hUcanon : U = canonSide (if a then U.swap else U) :=
    canonSide_eq_of_mem hUP hUle
  have hVcanon : V = canonSide (if b then V.swap else V) :=
    canonSide_eq_of_mem hVQ hVle
  rcases hcases with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hs : leProd (canonSide X) (canonSide Y) := by
      rw [hUcanon, hVcanon, hA, hB] at hsort
      exact hsort
    rw [hUcanon, hVcanon, hA, hB]
    exact (sort2_eq_of_leProd hs).symm
  · have hs : leProd (canonSide Y) (canonSide X) := by
      rw [hUcanon, hVcanon, hA, hB] at hsort
      exact hsort
    rw [hUcanon, hVcanon, hA, hB, ← sort2_symm]
    exact (sort2_eq_of_leProd hs).symm

/-- Second preimage when `X` is a square: flip the flag on the `X` side. -/
private def preimage2sqX (X Y : ℕ × ℕ) : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  if leProd (canonSide X) (canonSide Y)
  then (sort2 (canonSide X) (canonSide Y), !(preimage X Y).2.1,
    (preimage X Y).2.2)
  else (sort2 (canonSide X) (canonSide Y), (preimage X Y).2.1,
    !(preimage X Y).2.2)

/-- Second preimage when `Y` is a square: flip the flag on the `Y` side. -/
private def preimage2sqY (X Y : ℕ × ℕ) : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  if leProd (canonSide X) (canonSide Y)
  then (sort2 (canonSide X) (canonSide Y), (preimage X Y).2.1,
    !(preimage X Y).2.2)
  else (sort2 (canonSide X) (canonSide Y), !(preimage X Y).2.1,
    (preimage X Y).2.2)

/-- Second preimage for a transpose pair: swap the two flags. -/
private def preimage2tr (X Y : ℕ × ℕ) : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool) :=
  (sort2 (canonSide X) (canonSide Y), (preimage X Y).2.2, (preimage X Y).2.1)

/-- A non-square rectangle differs from its transpose. -/
private theorem ne_swap_of_not_square {U : ℕ × ℕ} (h : U.1 ≠ U.2) :
    U ≠ U.swap := by
  exact mt (congrArg Prod.fst) h

/-- The canonical pair underlying every fiber element is canonical. -/
private theorem canon_mem_of_preimage {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) :
    sort2 (canonSide X) (canonSide Y) ∈ canon N := by
  have ht := preimage_mem hδ
  unfold fiber at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨hat, -⟩ := ht
  unfold ATagged preimage at hat
  rw [Finset.mem_product] at hat
  exact hat.1

/-- The canonical flags reproduce the sides (sorted orientation). -/
private theorem preimage_flag_eqs_pos {N : ℕ} {X Y : ℕ × ℕ}
    (_hδ : (X, Y) ∈ diagrams N) (hs : leProd (canonSide X) (canonSide Y)) :
    (if (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1))
      then (canonSide X).swap else canonSide X) = X ∧
    (if (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))
      then (canonSide Y).swap else canonSide Y) = Y := by
  rw [ite_eq_left hs, ite_eq_left hs]
  exact ⟨canonSide_untranspose X, canonSide_untranspose Y⟩

/-- The canonical flags reproduce the sides (swapped orientation). -/
private theorem preimage_flag_eqs_neg {N : ℕ} {X Y : ℕ × ℕ}
    (_hδ : (X, Y) ∈ diagrams N) (hs : ¬ leProd (canonSide X) (canonSide Y)) :
    (if (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1))
      then (canonSide Y).swap else canonSide Y) = Y ∧
    (if (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))
      then (canonSide X).swap else canonSide X) = X := by
  rw [ite_eq_right hs, ite_eq_right hs]
  exact ⟨canonSide_untranspose Y, canonSide_untranspose X⟩

/-- Fiber elements: canonical pair plus flag equations (sorted orientation). -/
private theorem fiber_classify_pos {N : ℕ} {X Y : ℕ × ℕ}
    (hs : leProd (canonSide X) (canonSide Y))
    {t : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool)}
    (ht : t ∈ fiber N (X, Y)) :
    ∃ a b : Bool, t = (((canonSide X, canonSide Y)), a, b) ∧
      (((if a then (canonSide X).swap else canonSide X) = X ∧
        (if b then (canonSide Y).swap else canonSide Y) = Y) ∨
       ((if a then (canonSide X).swap else canonSide X) = Y ∧
        (if b then (canonSide Y).swap else canonSide Y) = X)) := by
  obtain ⟨c, a, b⟩ := t
  have hceq := fiber_canon_eq ht
  change c = sort2 (canonSide X) (canonSide Y) at hceq
  rw [sort2_eq_of_leProd hs] at hceq
  subst hceq
  refine ⟨a, b, rfl, ?_⟩
  unfold fiber at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨-, hglue⟩ := ht
  unfold diagOf glue at hglue
  simp only at hglue
  exact sort2_eq_cases hglue

/-- Fiber elements: canonical pair plus flag equations (swapped orientation). -/
private theorem fiber_classify_neg {N : ℕ} {X Y : ℕ × ℕ}
    (hs : ¬ leProd (canonSide X) (canonSide Y))
    {t : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool × Bool)}
    (ht : t ∈ fiber N (X, Y)) :
    ∃ a b : Bool, t = (((canonSide Y, canonSide X)), a, b) ∧
      (((if a then (canonSide Y).swap else canonSide Y) = X ∧
        (if b then (canonSide X).swap else canonSide X) = Y) ∨
       ((if a then (canonSide Y).swap else canonSide Y) = Y ∧
        (if b then (canonSide X).swap else canonSide X) = X)) := by
  obtain ⟨c, a, b⟩ := t
  have hceq := fiber_canon_eq ht
  change c = sort2 (canonSide X) (canonSide Y) at hceq
  rw [sort2_eq_swap_of_not_leProd hs] at hceq
  subst hceq
  refine ⟨a, b, rfl, ?_⟩
  unfold fiber at ht
  rw [Finset.mem_filter] at ht
  obtain ⟨-, hglue⟩ := ht
  unfold diagOf glue at hglue
  simp only at hglue
  exact sort2_eq_cases hglue

/-- A canonical side reproducing another rectangle forces equality up to
transpose. -/
private theorem canonSide_repro {X Z : ℕ × ℕ} {a : Bool}
    (h : (if a then (canonSide X).swap else canonSide X) = Z) :
    X = Z ∨ X = Z.swap := by
  have hPX : (if a then (canonSide X).swap else canonSide X) = X ∨
      (if a then (canonSide X).swap else canonSide X) = X.swap := by
    rcases canonSide_mem X with hX | hX <;> rw [hX]
    · by_cases ha : a = true <;> simp [ha]
    · by_cases ha : a = true <;> simp [ha, Prod.swap_swap]
  rcases hPX with hPX | hPX
  · exact Or.inl (by rw [hPX] at h; exact h)
  · rw [hPX] at h
    exact Or.inr (Prod.swap_eq_iff_eq_swap.mp h)

/-- Explicit canonical preimage (sorted orientation). -/
private theorem preimage_eq_pos {X Y : ℕ × ℕ}
    (hs : leProd (canonSide X) (canonSide Y)) :
    preimage X Y = (((canonSide X, canonSide Y)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage
  rw [sort2_eq_of_leProd hs]

/-- Explicit canonical preimage (swapped orientation). -/
private theorem preimage_eq_neg {X Y : ℕ × ℕ}
    (hs : ¬ leProd (canonSide X) (canonSide Y)) :
    preimage X Y = (((canonSide Y, canonSide X)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage
  rw [sort2_eq_swap_of_not_leProd hs]

/-- Explicit `X`-square second preimage (sorted orientation). -/
private theorem preimage2sqX_eq_pos {X Y : ℕ × ℕ}
    (hs : leProd (canonSide X) (canonSide Y)) :
    preimage2sqX X Y = (((canonSide X, canonSide Y)),
      !(if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage2sqX
  rw [ite_eq_left hs]
  unfold preimage
  simp only [sort2_eq_of_leProd hs]

/-- Explicit `X`-square second preimage (swapped orientation). -/
private theorem preimage2sqX_eq_neg {X Y : ℕ × ℕ}
    (hs : ¬ leProd (canonSide X) (canonSide Y)) :
    preimage2sqX X Y = (((canonSide Y, canonSide X)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      !(if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage2sqX
  rw [ite_eq_right hs]
  unfold preimage
  simp only [sort2_eq_swap_of_not_leProd hs]

/-- Explicit `Y`-square second preimage (sorted orientation). -/
private theorem preimage2sqY_eq_pos {X Y : ℕ × ℕ}
    (hs : leProd (canonSide X) (canonSide Y)) :
    preimage2sqY X Y = (((canonSide X, canonSide Y)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      !(if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage2sqY
  rw [ite_eq_left hs]
  unfold preimage
  simp only [sort2_eq_of_leProd hs]

/-- Explicit `Y`-square second preimage (swapped orientation). -/
private theorem preimage2sqY_eq_neg {X Y : ℕ × ℕ}
    (hs : ¬ leProd (canonSide X) (canonSide Y)) :
    preimage2sqY X Y = (((canonSide Y, canonSide X)),
      !(if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1))) := by
  unfold preimage2sqY
  rw [ite_eq_right hs]
  unfold preimage
  simp only [sort2_eq_swap_of_not_leProd hs]

/-- Explicit transpose second preimage (sorted orientation). -/
private theorem preimage2tr_eq_pos {X Y : ℕ × ℕ}
    (hs : leProd (canonSide X) (canonSide Y)) :
    preimage2tr X Y = (((canonSide X, canonSide Y)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1))) := by
  unfold preimage2tr
  unfold preimage
  simp only [sort2_eq_of_leProd hs]

/-- Explicit transpose second preimage (swapped orientation). -/
private theorem preimage2tr_eq_neg {X Y : ℕ × ℕ}
    (hs : ¬ leProd (canonSide X) (canonSide Y)) :
    preimage2tr X Y = (((canonSide Y, canonSide X)),
      (if leProd (canonSide X) (canonSide Y) then decide (Y.2 < Y.1)
        else decide (X.2 < X.1)),
      (if leProd (canonSide X) (canonSide Y) then decide (X.2 < X.1)
        else decide (Y.2 < Y.1))) := by
  unfold preimage2tr
  unfold preimage
  simp only [sort2_eq_swap_of_not_leProd hs]

/-- Generic diagrams have singleton fibers. -/
private theorem fiber_eq_singleton {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (nsqX : X.1 ≠ X.2) (nsqY : Y.1 ≠ Y.2) (ntr : X ≠ Y.swap) :
    fiber N (X, Y) = {preimage X Y} := by
  have hnsX : canonSide X ≠ (canonSide X).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqX ((canonSide_square_iff X).mp hcon)
  have hnsY : canonSide Y ≠ (canonSide Y).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqY ((canonSide_square_iff Y).mp hcon)
  apply Finset.ext
  intro t
  simp only [Finset.mem_singleton]
  constructor
  · intro ht
    by_cases hs : leProd (canonSide X) (canonSide Y)
    · obtain ⟨a, b, teq, hord⟩ := fiber_classify_pos hs ht
      obtain ⟨heX, heY⟩ := preimage_flag_eqs_pos hδ hs
      have close : ∀ {a b : Bool},
          (if a then (canonSide X).swap else canonSide X) = X →
          (if b then (canonSide Y).swap else canonSide Y) = Y →
          (((canonSide X, canonSide Y)), a, b) = preimage X Y := by
        intro a b hP hQ
        have ha : a = (if leProd (canonSide X) (canonSide Y)
            then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
          flag_unique hP heX hnsX
        have hb : b = (if leProd (canonSide X) (canonSide Y)
            then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
          flag_unique hQ heY hnsY
        rw [ha, hb, preimage_eq_pos hs]
      rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
      · rw [teq]
        exact close hP hQ
      · have hcross := canonSide_repro hP
        rcases hcross with heq | htr
        · rw [← heq] at hP
          rw [heq] at hQ
          rw [teq]
          exact close hP hQ
        · exfalso
          exact ntr htr
    · obtain ⟨a, b, teq, hord⟩ := fiber_classify_neg hs ht
      obtain ⟨heY, heX⟩ := preimage_flag_eqs_neg hδ hs
      have close : ∀ {a b : Bool},
          (if a then (canonSide Y).swap else canonSide Y) = Y →
          (if b then (canonSide X).swap else canonSide X) = X →
          (((canonSide Y, canonSide X)), a, b) = preimage X Y := by
        intro a b hP hQ
        have ha : a = (if leProd (canonSide X) (canonSide Y)
            then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
          flag_unique hP heY hnsY
        have hb : b = (if leProd (canonSide X) (canonSide Y)
            then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
          flag_unique hQ heX hnsX
        rw [ha, hb, preimage_eq_neg hs]
      rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
      · have hcross := canonSide_repro hP
        rcases hcross with heq | htr
        · rw [← heq] at hP
          rw [heq] at hQ
          rw [teq]
          exact close hP hQ
        · exfalso
          exact ntr (Prod.swap_eq_iff_eq_swap.mp htr.symm)
      · rw [teq]
        exact close hP hQ
  · intro h
    rw [h]
    exact preimage_mem hδ

/-- `X`-square diagrams have doubleton fibers (sorted orientation). -/
private theorem fiber_eq_pair_sqX_pos {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (hs : leProd (canonSide X) (canonSide Y))
    (sqX : X.1 = X.2) (nsqY : Y.1 ≠ Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqX X Y} := by
  have hX' : canonSide X = X := canonSide_eq_self sqX.le
  have hnsY : canonSide Y ≠ (canonSide Y).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqY ((canonSide_square_iff Y).mp hcon)
  have hne : X ≠ Y := by
    intro heq
    apply nsqY
    rw [← heq]
    exact sqX
  have htr : X ≠ Y.swap := fun h =>
    transpose_not_square hδ h2sq ⟨h, Or.inl sqX⟩
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heX, heY⟩ := preimage_flag_eqs_pos hδ hs
  have hP1 : (if !(if leProd (canonSide X) (canonSide Y)
      then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      then (canonSide X).swap else canonSide X) = X := by
    have hsw : (canonSide X).swap = canonSide X := by
      rw [hX']
      exact Prod.ext sqX.symm sqX
    rw [hsw]
    by_cases hc : (!(if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1))) = true
    · rw [ite_eq_left hc]
      exact hX'
    · rw [ite_eq_right hc]
      exact hX'
  have ht1 : preimage2sqX X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2sqX_eq_pos hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_of_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2sqX_eq_pos hs]
      unfold diagOf glue
      simp only
      rw [hP1, heY]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_pos hs ht
    have close0 : (if a then (canonSide X).swap else canonSide X) = X →
        (if b then (canonSide Y).swap else canonSide Y) = Y →
        t = preimage X Y ∨ t = preimage2sqX X Y := by
      intro hP hQ
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hQ heY hnsY
      by_cases ha0 : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      · left
        rw [teq, ha0, hb, preimage_eq_pos hs]
      · right
        have ha1 := Bool.eq_not_of_ne ha0
        rw [teq, ha1, hb, preimage2sqX_eq_pos hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · exact close0 hP hQ
    · have hcross := canonSide_repro hP
      rcases hcross with heq | htr'
      · exfalso
        exact hne heq
      · exfalso
        exact htr htr'
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- `X`-square diagrams have doubleton fibers (swapped orientation). -/
private theorem fiber_eq_pair_sqX_neg {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (hs : ¬ leProd (canonSide X) (canonSide Y))
    (sqX : X.1 = X.2) (nsqY : Y.1 ≠ Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqX X Y} := by
  have hX' : canonSide X = X := canonSide_eq_self sqX.le
  have hnsY : canonSide Y ≠ (canonSide Y).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqY ((canonSide_square_iff Y).mp hcon)
  have hne : X ≠ Y := by
    intro heq
    apply nsqY
    rw [← heq]
    exact sqX
  have htr : X ≠ Y.swap := fun h =>
    transpose_not_square hδ h2sq ⟨h, Or.inl sqX⟩
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heY, heX⟩ := preimage_flag_eqs_neg hδ hs
  have hQ1 : (if !(if leProd (canonSide X) (canonSide Y)
      then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      then (canonSide X).swap else canonSide X) = X := by
    have hsw : (canonSide X).swap = canonSide X := by
      rw [hX']
      exact Prod.ext sqX.symm sqX
    rw [hsw]
    by_cases hc : (!(if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1))) = true
    · rw [ite_eq_left hc]
      exact hX'
    · rw [ite_eq_right hc]
      exact hX'
  have ht1 : preimage2sqX X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2sqX_eq_neg hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_swap_of_not_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2sqX_eq_neg hs]
      unfold diagOf glue
      simp only
      rw [heY, hQ1, sort2_symm]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_neg hs ht
    have close0 : (if a then (canonSide Y).swap else canonSide Y) = Y →
        (if b then (canonSide X).swap else canonSide X) = X →
        t = preimage X Y ∨ t = preimage2sqX X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hP heY hnsY
      by_cases hb0 : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      · left
        rw [teq, ha, hb0, preimage_eq_neg hs]
      · right
        have hb1 := Bool.eq_not_of_ne hb0
        rw [teq, ha, hb1, preimage2sqX_eq_neg hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · have hcross := canonSide_repro hP
      rcases hcross with heq | htr'
      · exfalso
        exact hne heq.symm
      · exfalso
        exact htr (Prod.swap_eq_iff_eq_swap.mp htr'.symm)
    · exact close0 hP hQ
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- `Y`-square diagrams have doubleton fibers (sorted orientation). -/
private theorem fiber_eq_pair_sqY_pos {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (hs : leProd (canonSide X) (canonSide Y))
    (nsqX : X.1 ≠ X.2) (sqY : Y.1 = Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqY X Y} := by
  have hY' : canonSide Y = Y := canonSide_eq_self sqY.le
  have hnsX : canonSide X ≠ (canonSide X).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqX ((canonSide_square_iff X).mp hcon)
  have hne : X ≠ Y := by
    intro heq
    apply nsqX
    rw [heq]
    exact sqY
  have htr : X ≠ Y.swap := fun h =>
    transpose_not_square hδ h2sq ⟨h, Or.inr sqY⟩
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heX, heY⟩ := preimage_flag_eqs_pos hδ hs
  have hQ1 : (if !(if leProd (canonSide X) (canonSide Y)
      then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      then (canonSide Y).swap else canonSide Y) = Y := by
    have hsw : (canonSide Y).swap = canonSide Y := by
      rw [hY']
      exact Prod.ext sqY.symm sqY
    rw [hsw]
    by_cases hc : (!(if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1))) = true
    · rw [ite_eq_left hc]
      exact hY'
    · rw [ite_eq_right hc]
      exact hY'
  have ht1 : preimage2sqY X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2sqY_eq_pos hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_of_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2sqY_eq_pos hs]
      unfold diagOf glue
      simp only
      rw [heX, hQ1]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_pos hs ht
    have close0 : (if a then (canonSide X).swap else canonSide X) = X →
        (if b then (canonSide Y).swap else canonSide Y) = Y →
        t = preimage X Y ∨ t = preimage2sqY X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hP heX hnsX
      by_cases hb0 : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      · left
        rw [teq, ha, hb0, preimage_eq_pos hs]
      · right
        have hb1 := Bool.eq_not_of_ne hb0
        rw [teq, ha, hb1, preimage2sqY_eq_pos hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · exact close0 hP hQ
    · have hcross := canonSide_repro hP
      rcases hcross with heq | htr'
      · exfalso
        exact hne heq
      · exfalso
        exact htr htr'
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- `Y`-square diagrams have doubleton fibers (swapped orientation). -/
private theorem fiber_eq_pair_sqY_neg {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (hs : ¬ leProd (canonSide X) (canonSide Y))
    (nsqX : X.1 ≠ X.2) (sqY : Y.1 = Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqY X Y} := by
  have hY' : canonSide Y = Y := canonSide_eq_self sqY.le
  have hnsX : canonSide X ≠ (canonSide X).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqX ((canonSide_square_iff X).mp hcon)
  have hne : X ≠ Y := by
    intro heq
    apply nsqX
    rw [heq]
    exact sqY
  have htr : X ≠ Y.swap := fun h =>
    transpose_not_square hδ h2sq ⟨h, Or.inr sqY⟩
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heY, heX⟩ := preimage_flag_eqs_neg hδ hs
  have hP1 : (if !(if leProd (canonSide X) (canonSide Y)
      then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      then (canonSide Y).swap else canonSide Y) = Y := by
    have hsw : (canonSide Y).swap = canonSide Y := by
      rw [hY']
      exact Prod.ext sqY.symm sqY
    rw [hsw]
    by_cases hc : (!(if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1))) = true
    · rw [ite_eq_left hc]
      exact hY'
    · rw [ite_eq_right hc]
      exact hY'
  have ht1 : preimage2sqY X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2sqY_eq_neg hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_swap_of_not_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2sqY_eq_neg hs]
      unfold diagOf glue
      simp only
      rw [hP1, heX, sort2_symm]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_neg hs ht
    have close0 : (if a then (canonSide Y).swap else canonSide Y) = Y →
        (if b then (canonSide X).swap else canonSide X) = X →
        t = preimage X Y ∨ t = preimage2sqY X Y := by
      intro hP hQ
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hQ heX hnsX
      by_cases ha0 : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      · left
        rw [teq, ha0, hb, preimage_eq_neg hs]
      · right
        have ha1 := Bool.eq_not_of_ne ha0
        rw [teq, ha1, hb, preimage2sqY_eq_neg hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · have hcross := canonSide_repro hP
      rcases hcross with heq | htr'
      · exfalso
        exact hne heq.symm
      · exfalso
        exact htr (Prod.swap_eq_iff_eq_swap.mp htr'.symm)
    · exact close0 hP hQ
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- `X`-square diagrams have doubleton fibers. -/
private theorem fiber_eq_pair_sqX {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (sqX : X.1 = X.2) (nsqY : Y.1 ≠ Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqX X Y} := by
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · exact fiber_eq_pair_sqX_pos hδ h2sq hs sqX nsqY
  · exact fiber_eq_pair_sqX_neg hδ h2sq hs sqX nsqY

/-- `Y`-square diagrams have doubleton fibers. -/
private theorem fiber_eq_pair_sqY {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N) (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    (nsqX : X.1 ≠ X.2) (sqY : Y.1 = Y.2) :
    fiber N (X, Y) = {preimage X Y, preimage2sqY X Y} := by
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · exact fiber_eq_pair_sqY_pos hδ h2sq hs nsqX sqY
  · exact fiber_eq_pair_sqY_neg hδ h2sq hs nsqX sqY

/-- Transpose-pair diagrams have doubleton fibers (sorted orientation). -/
private theorem fiber_eq_pair_tr_pos {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (hs : leProd (canonSide X) (canonSide Y))
    (nsqX : X.1 ≠ X.2) (nsqY : Y.1 ≠ Y.2) (tr : X = Y.swap) :
    fiber N (X, Y) = {preimage X Y, preimage2tr X Y} := by
  have hXY' : canonSide X = canonSide Y := by
    rw [tr]
    exact canonSide_swap Y
  have hnsX : canonSide X ≠ (canonSide X).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqX ((canonSide_square_iff X).mp hcon)
  have hnsY : canonSide Y ≠ (canonSide Y).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqY ((canonSide_square_iff Y).mp hcon)
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heX, heY⟩ := preimage_flag_eqs_pos hδ hs
  have hP1 : (if (if leProd (canonSide X) (canonSide Y)
      then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      then (canonSide X).swap else canonSide X) = Y := by
    rw [ite_eq_left hs]
    have h := canonSide_untranspose Y
    rw [← hXY'] at h
    exact h
  have hQ1 : (if (if leProd (canonSide X) (canonSide Y)
      then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      then (canonSide Y).swap else canonSide Y) = X := by
    rw [ite_eq_left hs]
    have h := canonSide_untranspose X
    rw [hXY'] at h
    exact h
  have ht1 : preimage2tr X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2tr_eq_pos hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_of_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2tr_eq_pos hs]
      unfold diagOf glue
      simp only
      rw [hP1, hQ1, sort2_symm]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_pos hs ht
    have close0 : (if a then (canonSide X).swap else canonSide X) = X →
        (if b then (canonSide Y).swap else canonSide Y) = Y →
        t = preimage X Y ∨ t = preimage2tr X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hP heX hnsX
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hQ heY hnsY
      left
      rw [teq, ha, hb, preimage_eq_pos hs]
    have close1 : (if a then (canonSide X).swap else canonSide X) = Y →
        (if b then (canonSide Y).swap else canonSide Y) = X →
        t = preimage X Y ∨ t = preimage2tr X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hP hP1 hnsX
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hQ hQ1 hnsY
      right
      rw [teq, ha, hb, preimage2tr_eq_pos hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · exact close0 hP hQ
    · exact close1 hP hQ
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- Transpose-pair diagrams have doubleton fibers (swapped orientation). -/
private theorem fiber_eq_pair_tr_neg {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (hs : ¬ leProd (canonSide X) (canonSide Y))
    (nsqX : X.1 ≠ X.2) (nsqY : Y.1 ≠ Y.2) (tr : X = Y.swap) :
    fiber N (X, Y) = {preimage X Y, preimage2tr X Y} := by
  have hXY' : canonSide X = canonSide Y := by
    rw [tr]
    exact canonSide_swap Y
  have hnsX : canonSide X ≠ (canonSide X).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqX ((canonSide_square_iff X).mp hcon)
  have hnsY : canonSide Y ≠ (canonSide Y).swap := by
    apply ne_swap_of_not_square
    intro hcon
    exact nsqY ((canonSide_square_iff Y).mp hcon)
  have hsort : leProd X Y := (mem_diagrams.mp hδ).1
  obtain ⟨heY, heX⟩ := preimage_flag_eqs_neg hδ hs
  have hP1 : (if (if leProd (canonSide X) (canonSide Y)
      then decide (Y.2 < Y.1) else decide (X.2 < X.1))
      then (canonSide Y).swap else canonSide Y) = X := by
    rw [ite_eq_right hs]
    have h := canonSide_untranspose X
    rw [hXY'] at h
    exact h
  have hQ1 : (if (if leProd (canonSide X) (canonSide Y)
      then decide (X.2 < X.1) else decide (Y.2 < Y.1))
      then (canonSide X).swap else canonSide X) = Y := by
    rw [ite_eq_right hs]
    have h := canonSide_untranspose Y
    rw [← hXY'] at h
    exact h
  have ht1 : preimage2tr X Y ∈ fiber N (X, Y) := by
    unfold fiber
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [preimage2tr_eq_neg hs]
      unfold ATagged
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · have hc := canon_mem_of_preimage hδ
        rw [sort2_eq_swap_of_not_leProd hs] at hc
        exact hc
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · rw [preimage2tr_eq_neg hs]
      unfold diagOf glue
      simp only
      rw [hP1, hQ1]
      exact sort2_eq_of_leProd hsort
  apply Finset.ext
  intro t
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨a, b, teq, hord⟩ := fiber_classify_neg hs ht
    have close0 : (if a then (canonSide Y).swap else canonSide Y) = Y →
        (if b then (canonSide X).swap else canonSide X) = X →
        t = preimage X Y ∨ t = preimage2tr X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hP heY hnsY
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hQ heX hnsX
      left
      rw [teq, ha, hb, preimage_eq_neg hs]
    have close1 : (if a then (canonSide Y).swap else canonSide Y) = X →
        (if b then (canonSide X).swap else canonSide X) = Y →
        t = preimage X Y ∨ t = preimage2tr X Y := by
      intro hP hQ
      have ha : a = (if leProd (canonSide X) (canonSide Y)
          then decide (Y.2 < Y.1) else decide (X.2 < X.1)) :=
        flag_unique hP hP1 hnsY
      have hb : b = (if leProd (canonSide X) (canonSide Y)
          then decide (X.2 < X.1) else decide (Y.2 < Y.1)) :=
        flag_unique hQ hQ1 hnsX
      right
      rw [teq, ha, hb, preimage2tr_eq_neg hs]
    rcases hord with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · exact close1 hP hQ
    · exact close0 hP hQ
  · intro h
    rcases h with rfl | rfl
    · exact preimage_mem hδ
    · exact ht1

/-- Transpose-pair diagrams have doubleton fibers. -/
private theorem fiber_eq_pair_tr {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (nsqX : X.1 ≠ X.2) (nsqY : Y.1 ≠ Y.2) (tr : X = Y.swap) :
    fiber N (X, Y) = {preimage X Y, preimage2tr X Y} := by
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · exact fiber_eq_pair_tr_pos hδ hs nsqX nsqY tr
  · exact fiber_eq_pair_tr_neg hδ hs nsqX nsqY tr

/-- The canonical and `X`-square second preimages differ. -/
private theorem preimage_ne_preimage2sqX {X Y : ℕ × ℕ} :
    preimage X Y ≠ preimage2sqX X Y := by
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · intro hcon
    have hflag := congrArg (fun t => t.2.1) hcon
    rw [preimage_eq_pos hs, preimage2sqX_eq_pos hs] at hflag
    have hcontra : (if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) =
        !(if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) := hflag
    exact (Bool.ne_not.mpr rfl) hcontra
  · intro hcon
    have hflag := congrArg (fun t => t.2.2) hcon
    rw [preimage_eq_neg hs, preimage2sqX_eq_neg hs] at hflag
    have hcontra : (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) =
        !(if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) := hflag
    exact (Bool.ne_not.mpr rfl) hcontra

/-- The canonical and `Y`-square second preimages differ. -/
private theorem preimage_ne_preimage2sqY {X Y : ℕ × ℕ} :
    preimage X Y ≠ preimage2sqY X Y := by
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · intro hcon
    have hflag := congrArg (fun t => t.2.2) hcon
    rw [preimage_eq_pos hs, preimage2sqY_eq_pos hs] at hflag
    have hcontra : (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) =
        !(if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) := hflag
    exact (Bool.ne_not.mpr rfl) hcontra
  · intro hcon
    have hflag := congrArg (fun t => t.2.1) hcon
    rw [preimage_eq_neg hs, preimage2sqY_eq_neg hs] at hflag
    have hcontra : (if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) =
        !(if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) := hflag
    exact (Bool.ne_not.mpr rfl) hcontra

/-- The canonical and transpose second preimages differ. -/
private theorem preimage_ne_preimage2tr {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (tr : X = Y.swap) (hne : X ≠ Y) :
    preimage X Y ≠ preimage2tr X Y := by
  have hXY' : canonSide X = canonSide Y := by
    rw [tr]
    exact canonSide_swap Y
  by_cases hs : leProd (canonSide X) (canonSide Y)
  · obtain ⟨heX, heY⟩ := preimage_flag_eqs_pos hδ hs
    have hP1 : (if (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1))
        then (canonSide X).swap else canonSide X) = Y := by
      rw [ite_eq_left hs]
      have h := canonSide_untranspose Y
      rw [← hXY'] at h
      exact h
    intro hcon
    have hflag := congrArg (fun t => t.2.1) hcon
    rw [preimage_eq_pos hs, preimage2tr_eq_pos hs] at hflag
    have hfab : (if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) =
        (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) := hflag
    have hX := heX
    rw [hfab] at hX
    exact hne (hX.symm.trans hP1)
  · obtain ⟨heY, heX⟩ := preimage_flag_eqs_neg hδ hs
    have hP1 : (if (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1))
        then (canonSide Y).swap else canonSide Y) = X := by
      rw [ite_eq_right hs]
      have h := canonSide_untranspose X
      rw [hXY'] at h
      exact h
    intro hcon
    have hflag := congrArg (fun t => t.2.1) hcon
    rw [preimage_eq_neg hs, preimage2tr_eq_neg hs] at hflag
    have hfab : (if leProd (canonSide X) (canonSide Y)
        then decide (X.2 < X.1) else decide (Y.2 < Y.1)) =
        (if leProd (canonSide X) (canonSide Y)
        then decide (Y.2 < Y.1) else decide (X.2 < X.1)) := hflag
    have hY := heY
    rw [hfab] at hY
    exact hne (hP1.symm.trans hY)

/-- Fiber cards from the paper's case table (`lemma-mult`): each diagram
has fiber card `[B]+[C]+[D]+[E]`. -/
private theorem fiber_card_eq {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ diagrams N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (fiber N (X, Y)).card =
      (if X.2 ≠ Y.2 then 1 else 0) + (if X.1 = X.2 ∨ Y.1 = Y.2 then 1 else 0) +
      (if X.2 = Y.2 then 1 else 0) + (if X = Y.swap then 1 else 0) := by
  by_cases sqX : X.1 = X.2
  · by_cases sqY : Y.1 = Y.2
    · exfalso
      exact not_both_square hδ h2sq ⟨sqX, sqY⟩
    · have hC : (if X.1 = X.2 ∨ Y.1 = Y.2 then (1:ℕ) else 0) = 1 :=
        ite_eq_left (Or.inl sqX)
      have hE : (if X = Y.swap then (1:ℕ) else 0) = 0 :=
        ite_eq_right (fun h => transpose_not_square hδ h2sq ⟨h, Or.inl sqX⟩)
      have hcard : (fiber N (X, Y)).card = 2 := by
        rw [fiber_eq_pair_sqX hδ h2sq sqX sqY]
        exact Finset.card_pair_eq_two_iff.mpr preimage_ne_preimage2sqX
      by_cases hcol : X.2 = Y.2
      · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 0 :=
          ite_eq_right (fun h => h hcol)
        have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
        rw [hB, hC, hD, hE]
        omega
      · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
        have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 0 := ite_eq_right hcol
        rw [hB, hC, hD, hE]
        omega
  · by_cases sqY : Y.1 = Y.2
    · have hC : (if X.1 = X.2 ∨ Y.1 = Y.2 then (1:ℕ) else 0) = 1 :=
        ite_eq_left (Or.inr sqY)
      have hE : (if X = Y.swap then (1:ℕ) else 0) = 0 :=
        ite_eq_right (fun h => transpose_not_square hδ h2sq ⟨h, Or.inr sqY⟩)
      have hcard : (fiber N (X, Y)).card = 2 := by
        rw [fiber_eq_pair_sqY hδ h2sq sqX sqY]
        exact Finset.card_pair_eq_two_iff.mpr preimage_ne_preimage2sqY
      by_cases hcol : X.2 = Y.2
      · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 0 :=
          ite_eq_right (fun h => h hcol)
        have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
        rw [hB, hC, hD, hE]
        omega
      · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
        have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 0 := ite_eq_right hcol
        rw [hB, hC, hD, hE]
        omega
    · by_cases tr : X = Y.swap
      · by_cases heq : X = Y
        · exfalso
          have hsq : X.1 = X.2 := by
            have h1 : X.1 = Y.2 := congrArg Prod.fst tr
            rw [heq] at h1 ⊢
            exact h1
          exact sqX hsq
        · have hC : (if X.1 = X.2 ∨ Y.1 = Y.2 then (1:ℕ) else 0) = 0 :=
            ite_eq_right (fun h => h.elim sqX sqY)
          have hE : (if X = Y.swap then (1:ℕ) else 0) = 1 := ite_eq_left tr
          have hcard : (fiber N (X, Y)).card = 2 := by
            rw [fiber_eq_pair_tr hδ sqX sqY tr]
            exact Finset.card_pair_eq_two_iff.mpr
              (preimage_ne_preimage2tr hδ tr heq)
          by_cases hcol : X.2 = Y.2
          · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 0 :=
              ite_eq_right (fun h => h hcol)
            have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
            rw [hB, hC, hD, hE]
            omega
          · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
            have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 0 := ite_eq_right hcol
            rw [hB, hC, hD, hE]
            omega
      · have hC : (if X.1 = X.2 ∨ Y.1 = Y.2 then (1:ℕ) else 0) = 0 :=
          ite_eq_right (fun h => h.elim sqX sqY)
        have hE : (if X = Y.swap then (1:ℕ) else 0) = 0 := ite_eq_right tr
        have hcard : (fiber N (X, Y)).card = 1 := by
          rw [fiber_eq_singleton hδ sqX sqY tr]
          exact Finset.card_singleton _
        by_cases hcol : X.2 = Y.2
        · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 0 :=
            ite_eq_right (fun h => h hcol)
          have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
          rw [hB, hC, hD, hE]
          omega
        · have hB : (if X.2 ≠ Y.2 then (1:ℕ) else 0) = 1 := ite_eq_left hcol
          have hD : (if X.2 = Y.2 then (1:ℕ) else 0) = 0 := ite_eq_right hcol
          rw [hB, hC, hD, hE]
          omega

/-- Summing fibers: `|A| = |B|+|C|+|D|+|E|` (`lemma-mult`). -/
private theorem card_ATagged_eq (N : ℕ)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (ATagged N).card =
      (Bset N).card + (Cset N).card + (Dset N).card + (Eset N).card := by
  have hmaps : (↑(ATagged N) : Set _).MapsTo diagOf ↑(diagrams N) := by
    intro t ht
    rw [Finset.mem_coe] at ht ⊢
    exact diagOf_mem ht
  have hfib : ∀ δ ∈ diagrams N,
      ((ATagged N).filter (fun t => diagOf t = δ)).card =
      (if δ.1.2 ≠ δ.2.2 then 1 else 0) +
        (if δ.1.1 = δ.1.2 ∨ δ.2.1 = δ.2.2 then 1 else 0) +
      (if δ.1.2 = δ.2.2 then 1 else 0) + (if δ.1 = δ.2.swap then 1 else 0) := by
    intro δ hδ
    obtain ⟨X, Y⟩ := δ
    exact fiber_card_eq hδ h2sq
  have hB : (Bset N).card =
      ∑ δ ∈ diagrams N, (if δ.1.2 ≠ δ.2.2 then 1 else 0) := by
    unfold Bset
    rw [Finset.card_filter]
  have hC : (Cset N).card =
      ∑ δ ∈ diagrams N, (if δ.1.1 = δ.1.2 ∨ δ.2.1 = δ.2.2 then 1 else 0) := by
    unfold Cset
    rw [Finset.card_filter]
  have hD : (Dset N).card =
      ∑ δ ∈ diagrams N, (if δ.1.2 = δ.2.2 then 1 else 0) := by
    unfold Dset
    rw [Finset.card_filter]
  have hE : (Eset N).card =
      ∑ δ ∈ diagrams N, (if δ.1 = δ.2.swap then 1 else 0) := by
    unfold Eset
    rw [Finset.card_filter]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Eq.trans (Finset.sum_congr rfl hfib) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← hB, ← hC, ← hD, ← hE]

/-! ## Sizes of the four regions -/

/-- Wider-first ordering: diagrams with different column counts as
partition tuples `((n₁, n₂), (k₁, k₂))`. -/
private def BtoNu2 : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ))
  | ((r1, c1), (r2, c2)) =>
    if c1 < c2 then ((c2, c1), (r2, r1)) else ((c1, c2), (r1, r2))

/-- Tuples as sorted rectangle pairs. -/
private def Nu2toB : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ))
  | ((n1, n2), (k1, k2)) => sort2 (k1, n1) (k2, n2)

/-- Wider-first ordering lands in the tuple set. -/
private theorem BtoNu2_mem {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ Bset N) : BtoNu2 (X, Y) ∈ nu2Finset N := by
  rw [mem_Bset] at hδ
  obtain ⟨hdiag, hne⟩ := hδ
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hne ⊢
  obtain ⟨hsort, h1x, h2x, h1y, h2y, hcells, b1x, b2x, b1y, b2y⟩ := hdiag
  simp only [BtoNu2]
  split
  · rw [mem_nu2Finset]
    simp only
    exact ⟨h2x, ‹c1 < c2›, h1y, h1x, by omega, b2y, b2x, b1y, b1x⟩
  · have hlt : c2 < c1 := by omega
    rw [mem_nu2Finset]
    simp only
    exact ⟨h2y, hlt, h1x, h1y, hcells, b2x, b2y, b1x, b1y⟩

/-- Tuples land in the different-column set. -/
private theorem Nu2toB_mem {N : ℕ} {P Q : ℕ × ℕ}
    (ht : (P, Q) ∈ nu2Finset N) : Nu2toB (P, Q) ∈ Bset N := by
  rw [mem_nu2Finset] at ht
  obtain ⟨n1, n2⟩ := P
  obtain ⟨k1, k2⟩ := Q
  simp only at ht ⊢
  obtain ⟨hn2, hlt, hk1, hk2, hcells, bn1, bn2, bk1, bk2⟩ := ht
  have hn1 : 1 ≤ n1 := by omega
  simp only [Nu2toB]
  by_cases hs : leProd (k1, n1) (k2, n2)
  · rw [sort2_eq_of_leProd hs, mem_Bset, mem_diagrams]
    simp only
    exact ⟨⟨hs, hk1, hn1, hk2, hn2, hcells, bk1, bn1, bk2, bn2⟩,
      ne_of_gt hlt⟩
  · rw [sort2_eq_swap_of_not_leProd hs, mem_Bset, mem_diagrams]
    simp only
    have hs' : leProd (k2, n2) (k1, n1) :=
      le_of_not_ge hs
    exact ⟨⟨hs', hk2, hn2, hk1, hn1, by omega, bk2, bn2, bk1, bn1⟩,
      ne_of_lt hlt⟩

/-- Round trip on diagrams. -/
private theorem Nu2toB_BtoNu2 {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ Bset N) : Nu2toB (BtoNu2 (X, Y)) = (X, Y) := by
  rw [mem_Bset] at hδ
  obtain ⟨hdiag, -⟩ := hδ
  have hsort : leProd X Y := (mem_diagrams.mp hdiag).1
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only [BtoNu2]
  split
  · simp only [Nu2toB]
    rw [sort2_symm]
    exact sort2_eq_of_leProd hsort
  · simp only [Nu2toB]
    exact sort2_eq_of_leProd hsort

/-- Round trip on tuples. -/
private theorem BtoNu2_Nu2toB {N : ℕ} {P Q : ℕ × ℕ}
    (ht : (P, Q) ∈ nu2Finset N) : BtoNu2 (Nu2toB (P, Q)) = (P, Q) := by
  rw [mem_nu2Finset] at ht
  obtain ⟨n1, n2⟩ := P
  obtain ⟨k1, k2⟩ := Q
  simp only at ht
  obtain ⟨-, hlt, -, -, -, -, -, -, -⟩ := ht
  simp only [Nu2toB]
  by_cases hs : leProd (k1, n1) (k2, n2)
  · rw [sort2_eq_of_leProd hs]
    simp only [BtoNu2]
    rw [ite_eq_right (not_lt_of_gt hlt)]
  · rw [sort2_eq_swap_of_not_leProd hs]
    simp only [BtoNu2]
    rw [ite_eq_left hlt]

/-- `|B| = ν₂(N)`: different-column diagrams biject with tuples. -/
private theorem card_Bset_eq (N : ℕ) : (Bset N).card = nu2 N := by
  unfold nu2
  apply Finset.card_bij (fun δ _ => BtoNu2 δ)
  · intro δ hδ
    exact BtoNu2_mem hδ
  · intro δ₁ h1 δ₂ h2 h
    have h' : BtoNu2 δ₁ = BtoNu2 δ₂ := h
    have e1 := Nu2toB_BtoNu2 h1
    have e2 := Nu2toB_BtoNu2 h2
    rw [h'] at e1
    rw [e1] at e2
    exact e2
  · intro t ht
    exact ⟨Nu2toB t, Nu2toB_mem ht, BtoNu2_Nu2toB ht⟩

/-- Rows of the (first) square side. -/
private def kOf : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | ((r1, c1), (r2, _c2)) => if r1 = c1 then r1 else r2

/-- Rows of the (first) non-square side. -/
private def otherRows : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | ((r1, c1), (r2, _c2)) => if r1 = c1 then r2 else r1

/-- Diagrams whose square side has `k` rows. -/
private def Cfiber (N k : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Cset N).filter fun δ => kOf δ = k

/-- A square side's row count lies in the sifted index set. -/
private theorem sqRow_mem_Kidx {N r c m : ℕ} (hr1 : 1 ≤ r) (hr : r = c)
    (hm : 1 ≤ m) (hcells : r * c + m = N) : r ∈ Kidx N := by
  have hsq : r * r < N := by
    have h1 : r * c = r * r := by rw [hr]
    omega
  have hle : r ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by
    rw [pow_two]
    omega)
  have hlt : r ^ 2 < N := by
    rw [pow_two]
    exact hsq
  unfold Kidx
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hr1, hle⟩, hlt⟩

/-- Every `C` diagram's square side is sifted. -/
private theorem kOf_mem {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ Cset N) : kOf (X, Y) ∈ Kidx N := by
  rw [mem_Cset] at hδ
  obtain ⟨hdiag, hsq⟩ := hδ
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hsq ⊢
  obtain ⟨-, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
  simp only [kOf]
  rcases hsq with hsqX | hsqY
  · rw [ite_eq_left hsqX]
    exact sqRow_mem_Kidx h1x hsqX (Nat.mul_pos h1y h2y) hcells
  · by_cases hsqX : r1 = c1
    · rw [ite_eq_left hsqX]
      exact sqRow_mem_Kidx h1x hsqX (Nat.mul_pos h1y h2y) hcells
    · rw [ite_eq_right hsqX]
      exact sqRow_mem_Kidx h1y hsqY (Nat.mul_pos h1x h2x)
        (by omega : r2 * c2 + r1 * c1 = N)

/-- Rebuild a diagram from its square size and other-side divisor. -/
private def CfromDiv (N k : ℕ) : ℕ → ((ℕ × ℕ) × (ℕ × ℕ))
  | d => sort2 (k, k) (d, (N - k ^ 2) / d)

/-- The other side's rows divide the cofactor. -/
private theorem fiberToDiv_mem {N k : ℕ} (hk : k ∈ Kidx N)
    {X Y : ℕ × ℕ} (hδ : (X, Y) ∈ Cfiber N k) :
    otherRows (X, Y) ∈ Nat.divisors (N - k ^ 2) := by
  have hk2 : k ^ 2 < N := by
    unfold Kidx at hk
    rw [Finset.mem_filter] at hk
    exact hk.2
  unfold Cfiber at hδ
  rw [Finset.mem_filter] at hδ
  obtain ⟨hC, hkOf⟩ := hδ
  rw [mem_Cset] at hC
  obtain ⟨hdiag, hsq⟩ := hC
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hsq hkOf ⊢
  obtain ⟨-, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
  simp only [kOf, otherRows] at hkOf ⊢
  rw [Nat.mem_divisors]
  refine ⟨?_, by omega⟩
  by_cases hsqX : r1 = c1
  · rw [ite_eq_left hsqX] at hkOf ⊢
    have e1 : r1 = k := hkOf
    have e2 : c1 = k := hsqX.symm.trans e1
    rw [e1, e2] at hcells
    exact ⟨c2, by rw [pow_two k]; omega⟩
  · rw [ite_eq_right hsqX] at hkOf ⊢
    have hsqY : r2 = c2 := hsq.resolve_left hsqX
    have e1 : r2 = k := hkOf
    have e2 : c2 = k := hsqY.symm.trans e1
    rw [e1, e2] at hcells
    exact ⟨c1, by rw [pow_two k]; omega⟩

/-- The rebuilt other side is not a square. -/
private theorem CfromDiv_nsq {N k : ℕ} (hk : k ∈ Kidx N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    {d : ℕ} (hd : d ∈ Nat.divisors (N - k ^ 2)) :
    d ≠ (N - k ^ 2) / d := by
  have hk2 : k ^ 2 < N := by
    unfold Kidx at hk
    rw [Finset.mem_filter] at hk
    exact hk.2
  rw [Nat.mem_divisors] at hd
  obtain ⟨hdvd, -⟩ := hd
  intro heq
  apply h2sq
  refine ⟨k, d, ?_⟩
  have h1 : d * ((N - k ^ 2) / d) = N - k ^ 2 :=
    Nat.mul_div_cancel' hdvd
  rw [← heq] at h1
  have hdd : d ^ 2 = d * d := pow_two d
  omega

/-- Rebuilt diagrams land in the fiber. -/
private theorem CfromDiv_mem {N k : ℕ} (hk : k ∈ Kidx N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    {d : ℕ} (hd : d ∈ Nat.divisors (N - k ^ 2)) :
    CfromDiv N k d ∈ Cfiber N k := by
  have hkf : k ∈ Finset.Icc 1 (Nat.sqrt N) ∧ k ^ 2 < N := by
    unfold Kidx at hk
    rw [Finset.mem_filter] at hk
    exact hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkf.1).1
  have hk2 : k ^ 2 < N := hkf.2
  have hkN : k < N + 1 := by
    have hle := Nat.sqrt_le_self N
    have hkk := (Finset.mem_Icc.mp hkf.1).2
    omega
  have hdvd : d ∣ N - k ^ 2 := (Nat.mem_divisors.mp hd).1
  have hm0 : 0 < N - k ^ 2 := by omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
  have hd1 : 1 ≤ d := hd0
  have hdm : d ≤ N - k ^ 2 := Nat.le_of_dvd hm0 hdvd
  have hdiv1 : 1 ≤ (N - k ^ 2) / d := Nat.div_pos hdm hd0
  have hdivle : (N - k ^ 2) / d < N + 1 := by
    have hle := Nat.div_le_self (N - k ^ 2) d
    omega
  have hdN : d < N + 1 := by omega
  have hdivmul : d * ((N - k ^ 2) / d) = N - k ^ 2 :=
    Nat.mul_div_cancel' hdvd
  have hkk : k ^ 2 = k * k := pow_two k
  have hcells : k * k + d * ((N - k ^ 2) / d) = N := by omega
  have hexcl : d ≠ (N - k ^ 2) / d := CfromDiv_nsq hk h2sq hd
  simp only [CfromDiv]
  unfold Cfiber
  rw [Finset.mem_filter]
  by_cases hs : leProd (k, k) (d, (N - k ^ 2) / d)
  · rw [sort2_eq_of_leProd hs]
    rw [mem_Cset, mem_diagrams]
    simp only
    refine ⟨⟨⟨hs, hk1, hk1, hd1, hdiv1, hcells, hkN, hkN, hdN, hdivle⟩,
      Or.inl trivial⟩, ?_⟩
    simp only [kOf]
    exact ite_eq_left trivial
  · rw [sort2_eq_swap_of_not_leProd hs]
    rw [mem_Cset, mem_diagrams]
    simp only
    have hs' : leProd (d, (N - k ^ 2) / d) (k, k) :=
      le_of_not_ge hs
    refine ⟨⟨⟨hs', hd1, hdiv1, hk1, hk1, by omega, hdN, hdivle, hkN, hkN⟩,
      Or.inr trivial⟩, ?_⟩
    simp only [kOf]
    rw [ite_eq_right hexcl]

/-- Round trip on fibers: rebuild after projecting. -/
private theorem CfromDiv_otherRows {N k : ℕ} (hk : k ∈ Kidx N)
    {X Y : ℕ × ℕ} (hδ : (X, Y) ∈ Cfiber N k) :
    CfromDiv N k (otherRows (X, Y)) = (X, Y) := by
  have hk2 : k ^ 2 < N := by
    unfold Kidx at hk
    rw [Finset.mem_filter] at hk
    exact hk.2
  have hkk : k ^ 2 = k * k := pow_two k
  unfold Cfiber at hδ
  rw [Finset.mem_filter] at hδ
  obtain ⟨hC, hkOf⟩ := hδ
  rw [mem_Cset] at hC
  obtain ⟨hdiag, hsq⟩ := hC
  have hsort : leProd X Y := (mem_diagrams.mp hdiag).1
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hsq hkOf hsort ⊢
  obtain ⟨-, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
  simp only [CfromDiv, kOf, otherRows] at hkOf ⊢
  by_cases hsqX : r1 = c1
  · rw [ite_eq_left hsqX] at hkOf ⊢
    have e1 : r1 = k := hkOf
    have e2 : c1 = k := hsqX.symm.trans e1
    rw [e1, e2] at hcells
    have hm : N - k ^ 2 = r2 * c2 := by omega
    have hdiv : (N - k ^ 2) / r2 = c2 := by
      rw [hm, mul_comm r2 c2]
      exact Nat.mul_div_cancel _ h1y
    have hX : (k, k) = (r1, c1) := by rw [e1, e2]
    have hY : (r2, (N - k ^ 2) / r2) = (r2, c2) := by rw [hdiv]
    rw [hX, hY]
    exact sort2_eq_of_leProd hsort
  · rw [ite_eq_right hsqX] at hkOf ⊢
    have hsqY : r2 = c2 := hsq.resolve_left hsqX
    have e1 : r2 = k := hkOf
    have e2 : c2 = k := hsqY.symm.trans e1
    rw [e1, e2] at hcells
    have hm : N - k ^ 2 = r1 * c1 := by omega
    have hdiv : (N - k ^ 2) / r1 = c1 := by
      rw [hm, mul_comm r1 c1]
      exact Nat.mul_div_cancel _ h1x
    have hY : (k, k) = (r2, c2) := by rw [e1, e2]
    have hX : (r1, (N - k ^ 2) / r1) = (r1, c1) := by rw [hdiv]
    rw [hY, hX, sort2_symm]
    exact sort2_eq_of_leProd hsort

/-- Round trip on divisors: project after rebuilding. -/
private theorem otherRows_CfromDiv {N k : ℕ} (hk : k ∈ Kidx N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    {d : ℕ} (hd : d ∈ Nat.divisors (N - k ^ 2)) :
    otherRows (CfromDiv N k d) = d := by
  have hexcl : d ≠ (N - k ^ 2) / d := CfromDiv_nsq hk h2sq hd
  simp only [CfromDiv]
  by_cases hs : leProd (k, k) (d, (N - k ^ 2) / d)
  · rw [sort2_eq_of_leProd hs]
    simp [otherRows]
  · rw [sort2_eq_swap_of_not_leProd hs]
    simp only [otherRows]
    rw [ite_eq_right hexcl]

/-- Each fiber counts divisors of the cofactor. -/
private theorem card_Cfiber_eq {N k : ℕ} (hk : k ∈ Kidx N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (Cfiber N k).card = ArithmeticFunction.sigma 0 (N - k ^ 2) := by
  have hbij : (Cfiber N k).card = (Nat.divisors (N - k ^ 2)).card := by
    apply Finset.card_bij' (fun δ _ => otherRows δ)
      (fun d _ => CfromDiv N k d)
    · intro δ hδ
      exact fiberToDiv_mem hk hδ
    · intro d hd
      exact CfromDiv_mem hk h2sq hd
    · intro δ hδ
      exact CfromDiv_otherRows hk hδ
    · intro d hd
      exact otherRows_CfromDiv hk h2sq hd
  rw [hbij]
  exact (ArithmeticFunction.sigma_zero_apply _).symm

/-- `|C| = S(N)`: summing divisor counts over square sizes. -/
private theorem card_Cset_eq (N : ℕ)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (Cset N).card = S N := by
  have hmaps : (↑(Cset N) : Set _).MapsTo kOf ↑(Kidx N) := by
    intro t ht
    rw [Finset.mem_coe] at ht ⊢
    exact kOf_mem ht
  have hfib : ∀ k ∈ Kidx N,
      ((Cset N).filter (fun t => kOf t = k)).card =
      ArithmeticFunction.sigma 0 (N - k ^ 2) := by
    intro k hk
    have h := card_Cfiber_eq hk h2sq
    exact h
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Eq.trans (Finset.sum_congr rfl hfib) ?_
  rfl

/-- Total rows of a same-column diagram. -/
private def Dsum : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | ((r1, _), (r2, _)) => r1 + r2

/-- Fewer rows of a same-column diagram. -/
private def Dmin : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ
  | ((r1, _), _) => r1

/-- Rebuild a diagram from total rows, fewer rows, and column count. -/
private def DfromPair (N d : ℕ) : ℕ → ((ℕ × ℕ) × (ℕ × ℕ))
  | r => ((r, N / d), (d - r, N / d))

/-- Same-column diagrams with `d` total rows. -/
private def Dfiber (N d : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Dset N).filter fun δ => Dsum δ = d

/-- Total rows divide `N`. -/
private theorem Dsum_mem {N : ℕ} {X Y : ℕ × ℕ}
    (hδ : (X, Y) ∈ Dset N) : Dsum (X, Y) ∈ Nat.divisors N := by
  rw [mem_Dset] at hδ
  obtain ⟨hdiag, hcol⟩ := hδ
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hcol ⊢
  obtain ⟨-, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
  simp only [Dsum]
  rw [Nat.mem_divisors]
  refine ⟨?_, ?_⟩
  · rw [← hcol] at hcells
    exact ⟨c1, by rw [right_distrib]; exact hcells.symm⟩
  · have h1 : 1 ≤ r1 * c1 := Nat.mul_pos h1x h2x
    have h2 : 1 ≤ r2 * c2 := Nat.mul_pos h1y h2y
    omega

/-- Fewer rows lie in the counting range. -/
private theorem Dmin_mem {N d : ℕ}
    {X Y : ℕ × ℕ} (hδ : (X, Y) ∈ Dfiber N d) :
    Dmin (X, Y) ∈ Finset.Icc 1 (d / 2) := by
  unfold Dfiber at hδ
  rw [Finset.mem_filter] at hδ
  obtain ⟨hD, hsum⟩ := hδ
  rw [mem_Dset] at hD
  obtain ⟨hdiag, hcol⟩ := hD
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hcol hsum ⊢
  obtain ⟨hsort, h1x, -, -, -, -, -, -, -, -⟩ := hdiag
  simp only [Dsum, Dmin] at hsum ⊢
  rw [Finset.mem_Icc]
  have hle : r1 ≤ r2 := by
    rw [leProd, Prod.Lex.toLex_le_toLex] at hsort
    rcases hsort with h | ⟨h, -⟩
    · exact le_of_lt h
    · exact le_of_eq h
  refine ⟨h1x, by omega⟩

/-- Rebuilt diagrams land in the fiber. -/
private theorem DfromPair_mem {N d : ℕ} (hd : d ∈ Nat.divisors N)
    {r : ℕ} (hr : r ∈ Finset.Icc 1 (d / 2)) :
    DfromPair N d r ∈ Dfiber N d := by
  have hdvd : d ∣ N := (Nat.mem_divisors.mp hd).1
  have hN0 : N ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hNpos
  have hdm : d ≤ N := Nat.le_of_dvd hNpos hdvd
  rw [Finset.mem_Icc] at hr
  obtain ⟨hr1, hr2⟩ := hr
  have hdiv1 : 1 ≤ N / d := Nat.div_pos hdm hd0
  have hdivN : N / d < N + 1 := by
    have hle := Nat.div_le_self N d
    omega
  have hrN : r < N + 1 := by omega
  have hdmr : d - r < N + 1 := by omega
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hdvd
  have hle : r ≤ d - r := by omega
  have hrdr : r + (d - r) = d := by omega
  have hcells : r * (N / d) + (d - r) * (N / d) = N := by
    have hfactor : r * (N / d) + (d - r) * (N / d)
        = (r + (d - r)) * (N / d) := by rw [right_distrib]
    rw [hfactor, hrdr]
    exact hmul
  simp only [DfromPair]
  unfold Dfiber
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [mem_Dset, mem_diagrams]
    simp only
    have hsort : leProd (r, N / d) (d - r, N / d) := by
      rw [leProd, Prod.Lex.toLex_le_toLex]
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inr ⟨h, le_refl _⟩
      · exact Or.inl h
    have h1dr : 1 ≤ d - r := by omega
    exact ⟨⟨hsort, hr1, hdiv1, h1dr, hdiv1, hcells, hrN, hdivN, hdmr,
      hdivN⟩, trivial⟩
  · simp only [Dsum]
    exact hrdr

/-- Round trip on fibers: rebuild after projecting. -/
private theorem DfromPair_Dmin {N d : ℕ}
    {X Y : ℕ × ℕ} (hδ : (X, Y) ∈ Dfiber N d) :
    DfromPair N d (Dmin (X, Y)) = (X, Y) := by
  unfold Dfiber at hδ
  rw [Finset.mem_filter] at hδ
  obtain ⟨hD, hsum⟩ := hδ
  rw [mem_Dset] at hD
  obtain ⟨hdiag, hcol⟩ := hD
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hcol hsum ⊢
  obtain ⟨-, h1x, -, -, -, hcells, -, -, -, -⟩ := hdiag
  simp only [DfromPair, Dmin, Dsum] at hsum ⊢
  have hd0 : 0 < d := by omega
  have hdc : d * c1 = N := by
    rw [← hcol] at hcells
    rw [← hsum, right_distrib]
    exact hcells
  have hdiv : N / d = c1 := by
    rw [← hdc]
    exact Nat.mul_div_cancel_left _ hd0
  have hdr : d - r1 = r2 := by omega
  rw [hdiv, hdr, ← hcol]

/-- Round trip on the range: project after rebuilding. -/
private theorem Dmin_DfromPair {N d r : ℕ} :
    Dmin (DfromPair N d r) = r := by
  simp only [DfromPair, Dmin]

/-- Each fiber counts `⌊d/2⌋`. -/
private theorem card_Dfiber_eq {N d : ℕ} (hd : d ∈ Nat.divisors N) :
    (Dfiber N d).card = d / 2 := by
  have hbij : (Dfiber N d).card = (Finset.Icc 1 (d / 2)).card := by
    apply Finset.card_bij' (fun δ _ => Dmin δ) (fun r _ => DfromPair N d r)
    · intro δ hδ
      exact Dmin_mem hδ
    · intro r hr
      exact DfromPair_mem hd hr
    · intro δ hδ
      exact DfromPair_Dmin hδ
    · intro r _
      exact Dmin_DfromPair
  rw [hbij, Nat.card_Icc]
  omega

/-- `|D| = ∑_{d|N} ⌊d/2⌋`. -/
private theorem card_Dset_eq (N : ℕ) :
    (Dset N).card = ∑ d ∈ Nat.divisors N, d / 2 := by
  have hmaps : (↑(Dset N) : Set _).MapsTo Dsum ↑(Nat.divisors N) := by
    intro t ht
    rw [Finset.mem_coe] at ht ⊢
    exact Dsum_mem ht
  have hfib : ∀ d ∈ Nat.divisors N,
      ((Dset N).filter (fun t => Dsum t = d)).card = d / 2 := by
    intro d hd
    have h := card_Dfiber_eq hd
    exact h
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl hfib

/-- Select a coordinate of the first side by flag. -/
private def Esel : (((ℕ × ℕ) × (ℕ × ℕ)) × Bool) → ℕ
  | (((r1, _), _), true) => r1
  | (((_, c1), _), false) => c1

/-- Rebuild a transpose pair from a divisor; flag records sort order. -/
private def EfromDiv (N : ℕ) : ℕ → (((ℕ × ℕ) × (ℕ × ℕ)) × Bool)
  | d => (sort2 (d, N / 2 / d) (N / 2 / d, d),
      decide (leProd (d, N / 2 / d) (N / 2 / d, d)))

/-- Selected coordinates divide `N/2`. -/
private theorem Esel_mem {N : ℕ} (heven : Even N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    {X Y : ℕ × ℕ} {b : Bool}
    (hδ : ((X, Y), b) ∈ (Eset N) ×ˢ Finset.univ) :
    Esel ((X, Y), b) ∈ Nat.divisors (N / 2) := by
  have hN0 : N ≠ 0 := by
    intro h
    apply h2sq
    exact ⟨0, 0, by simp [h]⟩
  obtain ⟨r, hr⟩ := heven
  have hm0 : 0 < N / 2 := by omega
  rw [Finset.mem_product] at hδ
  obtain ⟨hE, -⟩ := hδ
  rw [mem_Eset] at hE
  obtain ⟨hdiag, hT⟩ := hE
  rw [mem_diagrams] at hdiag
  obtain ⟨r1, c1⟩ := X
  obtain ⟨r2, c2⟩ := Y
  simp only at hdiag hT ⊢
  obtain ⟨-, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
  have e1 : r1 = c2 := congrArg Prod.fst hT
  have e2 : c1 = r2 := congrArg Prod.snd hT
  have h1 : r2 * c2 = r1 * c1 := by rw [e1, e2]; exact mul_comm _ _
  have hcsq : r1 * c1 + (r1 * c1) = N := by omega
  have hm : N / 2 = r1 * c1 := by omega
  have hne : N / 2 ≠ 0 := ne_of_gt hm0
  cases b
  · simp only [Esel]
    rw [Nat.mem_divisors]
    exact ⟨⟨r1, by rw [mul_comm c1 r1]; exact hm⟩, hne⟩
  · simp only [Esel]
    rw [Nat.mem_divisors]
    exact ⟨⟨c1, hm⟩, hne⟩

/-- Rebuilt pairs land in the product. -/
private theorem EfromDiv_mem {N : ℕ} (heven : Even N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N)
    {d : ℕ} (hd : d ∈ Nat.divisors (N / 2)) :
    EfromDiv N d ∈ (Eset N) ×ˢ Finset.univ := by
  have hN0 : N ≠ 0 := by
    intro h
    apply h2sq
    exact ⟨0, 0, by simp [h]⟩
  obtain ⟨r, hr⟩ := heven
  have hm0 : 0 < N / 2 := by omega
  have h2m : 2 * (N / 2) = N := by omega
  have hdvd : d ∣ N / 2 := (Nat.mem_divisors.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
  have hd1 : 1 ≤ d := hd0
  have hdm : d ≤ N / 2 := Nat.le_of_dvd hm0 hdvd
  have hdiv1 : 1 ≤ (N / 2) / d := Nat.div_pos hdm hd0
  have hdivN : (N / 2) / d < N + 1 := by
    have hle := Nat.div_le_self (N / 2) d
    omega
  have hdN : d < N + 1 := by omega
  have hmul : d * ((N / 2) / d) = N / 2 := Nat.mul_div_cancel' hdvd
  have hcells : d * ((N / 2) / d) + (N / 2) / d * d = N := by
    have hcomm : (N / 2) / d * d = d * ((N / 2) / d) := mul_comm _ _
    omega
  simp only [EfromDiv]
  rw [Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  by_cases hs : leProd (d, (N / 2) / d) ((N / 2) / d, d)
  · rw [sort2_eq_of_leProd hs]
    rw [mem_Eset, mem_diagrams]
    simp only
    refine ⟨⟨hs, hd1, hdiv1, hdiv1, hd1, hcells, hdN, hdivN, hdivN,
      hdN⟩, ?_⟩
    rfl
  · rw [sort2_eq_swap_of_not_leProd hs]
    rw [mem_Eset, mem_diagrams]
    simp only
    have hcomm : ((N / 2) / d) * d = d * ((N / 2) / d) := mul_comm _ _
    exact ⟨⟨le_of_not_ge hs, hdiv1, hd1, hd1, hdiv1, by omega, hdivN, hdN, hdN, hdivN⟩, rfl⟩

/-- The flag records the sort order, so rebuilding is injective. -/
private theorem EfromDiv_injective (N : ℕ) :
    Function.Injective (EfromDiv N) := by
  intro d₁ d₂ h
  simp only [EfromDiv] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hpair, hflag⟩ := h
  have hiff : leProd (d₁, N / 2 / d₁) (N / 2 / d₁, d₁) ↔
      leProd (d₂, N / 2 / d₂) (N / 2 / d₂, d₂) :=
    decide_eq_decide.mp hflag
  by_cases h1 : leProd (d₁, N / 2 / d₁) (N / 2 / d₁, d₁)
  · have h2 := hiff.mp h1
    rw [sort2_eq_of_leProd h1, sort2_eq_of_leProd h2] at hpair
    simp only [Prod.mk.injEq] at hpair
    exact hpair.1.1
  · have h2 := hiff.not.mp h1
    rw [sort2_eq_swap_of_not_leProd h1,
      sort2_eq_swap_of_not_leProd h2] at hpair
    simp only [Prod.mk.injEq] at hpair
    exact hpair.1.2

/-- Every transpose pair with a flag is rebuilt from its selected divisor. -/
private theorem E_image_eq {N : ℕ} (heven : Even N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (Eset N) ×ˢ (Finset.univ : Finset Bool) =
      (Nat.divisors (N / 2)).image (EfromDiv N) := by
  have hsq : ¬ IsSquare (N / 2) := by
    rintro ⟨r, hr⟩
    obtain ⟨m, hm⟩ := heven
    have hN2 : N / 2 = m := by omega
    rw [hN2] at hr
    exact h2sq ⟨r, r, by rw [pow_two]; omega⟩
  ext e
  constructor
  · intro he
    rw [Finset.mem_product] at he
    obtain ⟨⟨X, Y⟩, b⟩ := e
    obtain ⟨hE, -⟩ := he
    refine Finset.mem_image.mpr
      ⟨Esel (((X, Y), b)), Esel_mem heven h2sq ?_, ?_⟩
    · rw [Finset.mem_product]; exact ⟨hE, Finset.mem_univ _⟩
    · rw [mem_Eset] at hE
      obtain ⟨hdiag, hT⟩ := hE
      rw [mem_diagrams] at hdiag
      obtain ⟨r1, c1⟩ := X
      obtain ⟨r2, c2⟩ := Y
      simp only at hdiag hT ⊢
      obtain ⟨hsort, h1x, h2x, h1y, h2y, hcells, -, -, -, -⟩ := hdiag
      have e1 : r1 = c2 := congrArg Prod.fst hT
      have e2 : c1 = r2 := congrArg Prod.snd hT
      subst e1; subst e2
      obtain ⟨r, hr⟩ := heven
      have h1 : c1 * r1 = r1 * c1 := mul_comm _ _
      have hcsq : r1 * c1 + (r1 * c1) = N := by omega
      have hm : N / 2 = r1 * c1 := by omega
      cases b
      · -- `b = false`: select `c1`, rebuild swaps.
        have hdiv2 : N / 2 / c1 = r1 := by
          rw [hm]; exact Nat.mul_div_cancel _ h2x
        have hnsort : ¬ leProd (c1, r1) (r1, c1) := by
          intro hcon
          have a := Prod.Lex.monotone_fst _ _ hsort
          have c := Prod.Lex.monotone_fst _ _ hcon
          have heq : r1 = c1 := le_antisymm a c
          exact hsq ⟨c1, by rw [heq] at hm; exact hm⟩
        simp only [Esel]
        simp only [EfromDiv, hdiv2, sort2_eq_swap_of_not_leProd hnsort]
        simp [hnsort]
      · -- `b = true`: select `r1`, rebuild keeps order.
        have hdiv : N / 2 / r1 = c1 := by
          rw [hm, mul_comm r1 c1]; exact Nat.mul_div_cancel _ h1x
        simp only [Esel]
        simp only [EfromDiv, hdiv, sort2_eq_of_leProd hsort]
        simp [hsort]
  · intro ha
    rw [Finset.mem_image] at ha
    obtain ⟨d, hd, rfl⟩ := ha
    exact EfromDiv_mem heven h2sq hd

/-- `2|E| = σ₀(N/2)` when `N` is not a sum of two squares. -/
private theorem card_Eset_eq {N : ℕ} (heven : Even N)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    2 * (Eset N).card = (Nat.divisors (N / 2)).card := by
  have himg := E_image_eq heven h2sq
  have hcard : ((Eset N) ×ˢ (Finset.univ : Finset Bool)).card =
      (Nat.divisors (N / 2)).card := by
    rw [himg]
    exact Finset.card_image_of_injective _ (EfromDiv_injective N)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hcard
  rw [mul_comm] at hcard
  exact hcard

/-! ## Divisor sums and the partition bridge -/

/-- Odd divisors of `2m` (`m` odd) biject with divisors of `m`. -/
private theorem odd_divisors_card {N m : ℕ} (hN : N = 2 * m) (hm : Odd m) :
    ((Nat.divisors N).filter (fun d => Odd d)).card =
      (Nat.divisors m).card := by
  apply congrArg Finset.card
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hN]
  constructor
  · rintro ⟨⟨hd, hn⟩, ho⟩
    exact ⟨(Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd, by omega⟩
  · rintro ⟨hd, hn⟩
    exact ⟨⟨hd.trans (dvd_mul_left m 2), by omega⟩,
      Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr hm).of_dvd_left hd)⟩

/-- Halves plus odd count make `σ₁`, by `2⌊d/2⌋ + d%2 = d`. -/
private theorem two_mul_sum_half_add_odd {N : ℕ} :
    2 * (∑ d ∈ Nat.divisors N, d / 2) +
      ((Nat.divisors N).filter (fun d => Odd d)).card =
      ArithmeticFunction.sigma 1 N := by
  have hmod : ∀ d : ℕ, d % 2 = (if Odd d then 1 else 0) := by
    intro d
    by_cases h : Odd d
    · rw [ite_eq_left h]; exact Nat.odd_iff.mp h
    · rw [ite_eq_right h]
      exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
  have hsum : ∑ d ∈ Nat.divisors N, d % 2 =
      ((Nat.divisors N).filter (fun d => Odd d)).card := by
    have h1 : ∑ d ∈ Nat.divisors N, d % 2 =
        ∑ d ∈ Nat.divisors N, (if Odd d then 1 else 0) :=
      Finset.sum_congr rfl (fun d _ => hmod d)
    rw [h1]
    exact Finset.sum_boole _ _
  have hterm : ∀ d ∈ Nat.divisors N, d = 2 * (d / 2) + d % 2 :=
    fun d _ => (Nat.div_add_mod d 2).symm
  have h1 : (∑ d ∈ Nat.divisors N, d) =
      ∑ d ∈ Nat.divisors N, (2 * (d / 2) + d % 2) :=
    Finset.sum_congr rfl hterm
  have hsplit := Finset.sum_add_distrib (s := Nat.divisors N)
    (f := fun d => 2 * (d / 2)) (g := fun d => d % 2)
  rw [ArithmeticFunction.sigma_one_apply, h1, hsplit, ← Finset.mul_sum, hsum]

/-- `2(|D|+|E|) = σ₁N` for `N = 2m`, `m` odd (`dc/DE`). -/
private theorem card_DE_eq {N m : ℕ} (hN : N = 2 * m) (hm : Odd m)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    2 * ((Dset N).card + (Eset N).card) =
      ArithmeticFunction.sigma 1 N := by
  have heven : Even N := ⟨m, by omega⟩
  have hN2 : N / 2 = m := by omega
  have hD := card_Dset_eq N
  have hE := card_Eset_eq heven h2sq
  have hodd := odd_divisors_card hN hm
  have hsplit := two_mul_sum_half_add_odd (N := N)
  rw [hN2] at hE
  rw [hD]
  omega

private theorem support_eq_pair {s : Finset ℕ} (hcard : s.card = 2) (hne : s.Nonempty) :
    s = {s.max' hne, s.min' hne} := by
  have hlt : s.min' hne < s.max' hne := Finset.min'_lt_max'_of_card s (by omega)
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · simp [Finset.insert_subset_iff, Finset.max'_mem, Finset.min'_mem]
  · rw [Finset.card_pair hlt.ne', hcard]

-- A partition determines the two rectangle heights via multiplicities of its largest and
-- smallest parts. Conversely, a tuple determines the multiset of replicated parts.
private theorem card_twoPartSizes_eq_nu2 (N : ℕ) :
    (Finset.univ.filter fun p : Partition N => p.parts.toFinset.card = 2).card = nu2 N := by
  let support_nonempty (p : Partition N)
      (hp : p ∈ Finset.univ.filter fun q : Partition N => q.parts.toFinset.card = 2) :
      p.parts.toFinset.Nonempty :=
    Finset.card_pos.mp (by
      rw [(Finset.mem_filter.mp hp).2]
      decide)
  let toTuple (p : Partition N)
      (hp : p ∈ Finset.univ.filter fun q : Partition N => q.parts.toFinset.card = 2) :=
    let hi := p.parts.toFinset.max' (support_nonempty p hp)
    let lo := p.parts.toFinset.min' (support_nonempty p hp)
    ((hi, lo), (p.parts.count hi, p.parts.count lo))
  refine Finset.card_bij toTuple ?_ ?_ ?_
  · intro p hp
    let hi := p.parts.toFinset.max' (support_nonempty p hp)
    let lo := p.parts.toFinset.min' (support_nonempty p hp)
    have hcard := (Finset.mem_filter.mp hp).2
    have hlohi : lo < hi := Finset.min'_lt_max'_of_card p.parts.toFinset (by omega)
    have hhi : hi ∈ p.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
    have hlo : lo ∈ p.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have hsum : p.parts.count hi * hi + p.parts.count lo * lo = N := by
      have h := (Finset.sum_multiset_count p.parts).symm.trans p.parts_sum
      rw [support_eq_pair hcard (support_nonempty p hp), Finset.sum_pair hlohi.ne'] at h
      simpa only [smul_eq_mul] using h
    have hhi_pos := p.parts_pos hhi
    have hlo_pos := p.parts_pos hlo
    have hcount_hi := Multiset.count_pos.mpr hhi
    have hcount_lo := Multiset.count_pos.mpr hlo
    change ((hi, lo), (p.parts.count hi, p.parts.count lo)) ∈ nu2Finset N
    refine mem_nu2Finset.mpr ⟨hlo_pos, hlohi, hcount_hi, hcount_lo, hsum, ?_, ?_, ?_, ?_⟩
    · exact Nat.lt_succ_of_le (le_of_mem_parts hhi)
    · exact Nat.lt_succ_of_le (le_of_mem_parts hlo)
    · nlinarith
    · nlinarith
  · intro p hp q hq heq
    have hps := support_eq_pair (Finset.mem_filter.mp hp).2 (support_nonempty p hp)
    have hqs := support_eq_pair (Finset.mem_filter.mp hq).2 (support_nonempty q hq)
    dsimp only [toTuple] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨hmax, hmin⟩, hcount_max, hcount_min⟩ := heq
    ext d
    by_cases hd : d = p.parts.toFinset.max' (support_nonempty p hp)
    · simpa only [hd, hmax] using hcount_max
    by_cases hd' : d = p.parts.toFinset.min' (support_nonempty p hp)
    · simpa only [hd', hmin] using hcount_min
    have hnot_p : d ∉ p.parts := by
      rw [← Multiset.mem_toFinset, hps]
      simp [hd, hd']
    have hnot_q : d ∉ q.parts := by
      rw [← Multiset.mem_toFinset, hqs, ← hmax, ← hmin]
      simp [hd, hd']
    rw [Multiset.count_eq_zero.mpr hnot_p, Multiset.count_eq_zero.mpr hnot_q]
  · rintro ⟨⟨hi, lo⟩, ⟨k, l⟩⟩ ht
    obtain ⟨hlo, hlt, hk, hl, hsum, -, -, -, -⟩ := mem_nu2Finset.mp ht
    change 0 < lo at hlo
    change lo < hi at hlt
    change 0 < k at hk
    change 0 < l at hl
    change k * hi + l * lo = N at hsum
    let parts := Multiset.replicate k hi + Multiset.replicate l lo
    have hpos : ∀ {d}, d ∈ parts → 0 < d := by
      simp only [parts, Multiset.mem_add, Multiset.mem_replicate]
      rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> omega
    have hpsum : parts.sum = N := by
      simp [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum]
    let p : Partition N := ⟨parts, hpos, hpsum⟩
    have hsupport : p.parts.toFinset = {hi, lo} := by
      simp [p, parts, Multiset.toFinset_add, hk.ne', hl.ne']
    have hcard : p.parts.toFinset.card = 2 := by rw [hsupport, Finset.card_pair hlt.ne']
    have hp : p ∈ Finset.univ.filter fun q : Partition N => q.parts.toFinset.card = 2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩
    refine ⟨p, hp, ?_⟩
    have hmax : p.parts.toFinset.max' (support_nonempty p hp) = hi := by
      simp [hsupport, hlt.le]
    have hmin : p.parts.toFinset.min' (support_nonempty p hp) = lo := by
      simp [hsupport, hlt.le]
    dsimp only [toTuple]
    rw [hmax, hmin]
    simp [p, parts, Multiset.count_add, Multiset.count_replicate, hlt.ne, hlt.ne']

/-- For `N = 2 * m` with `m` odd and `N` not a sum of two squares, the number of partitions
with exactly two distinct part sizes, plus the sum of `σ₀(N - k²)` over positive `k` with
`k² < N`, plus `σ₁(N) / 2`, is divisible by four. -/
public theorem card_twoPartSizes_add_sigma_modEq_zero {N m : ℕ} (hN : N = 2 * m) (hm : Odd m)
    (h2sq : ¬ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N) :
    (Finset.univ.filter fun p : Partition N => p.parts.toFinset.card = 2).card +
      (∑ k ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun k => k ^ 2 < N),
        ArithmeticFunction.sigma 0 (N - k ^ 2)) +
      ArithmeticFunction.sigma 1 N / 2 ≡ 0 [MOD 4] := by
  rw [card_twoPartSizes_eq_nu2]
  change nu2 N + S N + ArithmeticFunction.sigma 1 N / 2 ≡ 0 [MOD 4]
  have hA := card_ATagged_eq N h2sq
  have hA4 := card_ATagged N
  have hB := card_Bset_eq N
  have hC := card_Cset_eq N h2sq
  have hDE := card_DE_eq hN hm h2sq
  have hsum : nu2 N + S N + ArithmeticFunction.sigma 1 N / 2 =
      4 * (canon N).card := by omega
  rw [hsum]
  exact Nat.modEq_zero_iff_dvd.mpr ⟨(canon N).card, rfl⟩

end Nat.Partition
