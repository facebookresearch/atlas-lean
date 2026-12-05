/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.IntervalCases

/-!
# Hilbert basis of the almost-IDP weighted simplex

The cone lattice points, their Hilbert basis, the homogenized vertices and the nine exceptional
columns for the weights `(1^(2n-1), 3n, 10n, 15n)`.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 13.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lattice points of the cone over a polytope.** For a set $P \subseteq \mathbb{R}^n$, a pair
$(t, w)$ with $t \in \mathbb{N}$ and $w \in \mathbb{Z}^n$ is a lattice point of the cone over $P$
when $w$ is a lattice point of the dilate $tP = \{t y : y \in P\}$.

For a convex polytope $P$ the slice of the cone over $P$ at height $t$ is $tP$, so this describes
the lattice points of the cone height by height, as in the definition of the integer
decomposition property.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def IsConeLatticePoint {n : ℕ} (P : Set (Fin n → ℝ))
    (a : ℕ × (Fin n → ℤ)) : Prop := IsLatticePoint (polytopeDilate a.1 P) a.2

/-- **Hilbert basis elements of the cone over a polytope.** Let $P \subseteq \mathbb{R}^n$. A pair
$a = (t, w)$ with $t \in \mathbb{N}$ and $w \in \mathbb{Z}^n$ is a Hilbert basis element of the
cone over $P$ when $a$ is a lattice point of that cone (that is, $w$ is a lattice point of
$tP = \{t y : y \in P\}$), $a \ne 0$, and $a$ is irreducible: whenever $a = b + c$ with $b$ and
$c$ lattice points of the cone over $P$, we have $b = 0$ or $c = 0$.

For a lattice polytope the cone is pointed, and its irreducible lattice points are exactly the
minimal generating set, the Hilbert basis, of the monoid of lattice points of the cone.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def IsHilbertBasisElement {n : ℕ} (P : Set (Fin n → ℝ))
    (a : ℕ × (Fin n → ℤ)) : Prop :=
  IsConeLatticePoint P a ∧ a ≠ 0 ∧
    ∀ b c : ℕ × (Fin n → ℤ), IsConeLatticePoint P b → IsConeLatticePoint P c →
      a = b + c → b = 0 ∨ c = 0

/-- **Hilbert basis of the cone over a polytope.** For $P \subseteq \mathbb{R}^n$, call a pair
$(t, w) \in \mathbb{N} \times \mathbb{Z}^n$ a cone lattice point of $P$ when $w$ is a lattice point
of the dilate $tP = \{t y : y \in P\}$. The Hilbert basis of $P$ is the set of nonzero cone
lattice points $a$ of $P$ that are irreducible: whenever $a = b + c$ with $b$ and $c$ cone
lattice points of $P$, one of $b$ and $c$ is zero.

For a nonempty lattice polytope $P$ the cone lattice points form a positive monoid, whose
irreducible nonzero elements are exactly its minimal generating set, so this is then an equivalent
formulation of the usual Hilbert basis.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def hilbertBasis {n : ℕ} (P : Set (Fin n → ℝ)) : Set (ℕ × (Fin n → ℤ)) :=
  {a | IsHilbertBasisElement P a}

/-- **Homogenized vertices of a weighted simplex.** For weights $q = (q_1, \dots, q_n)$, the
homogenized vertex set is the subset of $\mathbb{N} \times \mathbb{Z}^n$ consisting of the
point $(1, -q) = (1, (-q_1, \dots, -q_n))$ and the points $(1, e_i)$ for $i = 1, \dots, n$, where
$e_i$ is the $i$th standard basis vector.

For the weights $q(n)$ of Theorem 13 this is the set $V(n)$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def homogenizedWeightedVertices {n : ℕ} (q : Fin n → ℕ) :
    Set (ℕ × (Fin n → ℤ)) :=
  {(1, fun i => -(q i : ℤ))} ∪ Set.range (fun i : Fin n => (1, Pi.single i (1 : ℤ)))

/-- **Exceptional Hilbert basis columns.** Let $n \ge 1$. Write $t_0, \dots, t_8$ for the
integer triples $(0,0,0)$, $(0,0,-1)$, $(0,-1,-1)$, $(0,-1,-2)$, $(0,-2,-3)$, $(-1,-3,-5)$,
$(-1,-4,-6)$, $(-2,-7,-10)$ and $(-3,-10,-15)$. For $j = 0, \dots, 8$ the $j$th exceptional
column is the pair $(h_j, v_j)$, where the height $h_j$ is $1$ for $j \le 6$ and $2$ for
$j = 7, 8$, and $v_j \in \mathbb{Z}^{2n+2}$ has its first $2n-1$ coordinates equal to $0$ and
its last three coordinates equal to $t_j$.

The source prints $t_5$ as $(0, -3, -5)$, a point outside the cone; it is $(-1, -3, -5)$ here.
For $n = 0$ the vector $v_j \in \mathbb{Z}^2$ consists of the first and third entries of $t_j$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def exceptionalHilbertColumn (n : ℕ) (j : Fin 9) :
    ℕ × (Fin (2 * n + 2) → ℤ) :=
  let triples : Fin 9 → Fin 3 → ℤ := ![
    ![0, 0, 0], ![0, 0, -1], ![0, -1, -1], ![0, -1, -2], ![0, -2, -3],
    ![-1, -3, -5], ![-1, -4, -6], ![-2, -7, -10], ![-3, -10, -15]]
  (if j.val < 7 then 1 else 2, fun i =>
    if i.val < 2 * n - 1 then 0
    else if _h0 : i.val = 2 * n - 1 then triples j 0
    else if _h1 : i.val = 2 * n then triples j 1
    else triples j 2)

private theorem cone_eq_zero_of_height_eq_zero {d : ℕ} (P : Set (Fin d → ℝ))
    (a : ℕ × (Fin d → ℤ)) (ha : IsConeLatticePoint P a) (h : a.1 = 0) : a = 0 := by
  obtain ⟨y, _, hy⟩ := ha
  apply Prod.ext h
  funext i
  have hi := congrFun hy i
  simpa [h] using hi

private theorem height_one_hilbert {d : ℕ} (P : Set (Fin d → ℝ))
    (x : Fin d → ℤ) (hx : IsLatticePoint P x) : IsHilbertBasisElement P (1, x) := by
  refine ⟨?_, by simp, ?_⟩
  · simpa [IsConeLatticePoint, polytopeDilate_one] using hx
  · intro b c hb hc h
    have hh : b.1 + c.1 = 1 := (congrArg Prod.fst h).symm
    rcases Nat.add_eq_one_iff.mp hh with h | h
    · exact Or.inl (cone_eq_zero_of_height_eq_zero P b hb h.1)
    · exact Or.inr (cone_eq_zero_of_height_eq_zero P c hc h.2)

private theorem vertices_hilbert {d : ℕ} (q : Fin d → ℕ) :
    homogenizedWeightedVertices q ⊆ hilbertBasis (weightedSimplex q) := by
  rintro a (h | ⟨i, rfl⟩)
  · obtain rfl := h
    apply height_one_hilbert
    apply subset_convexHull ℝ _
    right
    simp only [Set.mem_singleton_iff]
    funext i
    simp
  · apply height_one_hilbert
    apply subset_convexHull ℝ _
    left
    refine ⟨i, ?_⟩
    funext j
    by_cases h : j = i <;> simp [h]

private theorem cone_coefficients {d : ℕ} (q : Fin d → ℕ)
    (a : ℕ × (Fin d → ℤ)) (ha : IsConeLatticePoint (weightedSimplex q) a) :
    ∃ c : Option (Fin d) → ℝ, (∀ i, 0 ≤ c i) ∧
      c none + ∑ i, c (some i) = a.1 ∧
      ∀ i, (a.2 i : ℝ) = c (some i) - (q i : ℝ) * c none := by
  classical
  obtain ⟨y, hy, hxy⟩ := ha
  let v : Option (Fin d) → Fin d → ℝ :=
    fun o => Option.elim o (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
  have hv : Set.range v = Set.range (fun i : Fin d => Pi.single i (1 : ℝ)) ∪
      {fun i => -(q i : ℝ)} := by
    ext z
    constructor
    · rintro ⟨o, rfl⟩
      cases o <;> simp [v]
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨some i, rfl⟩
      · exact ⟨none, rfl⟩
  change y ∈ convexHull ℝ _ at hy
  rw [← hv, convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hs, heq⟩ := hy
  let u : Option (Fin d) → ℝ := fun o => if o ∈ s then w o else 0
  have hu : ∀ o, 0 ≤ u o := by
    intro o
    dsimp [u]
    split_ifs with h
    · exact hw o h
    · exact le_rfl
  have hus : ∑ o, u o = 1 := by simpa [u] using hs
  have huy : ∑ o, u o • v o = y := by
    simpa [u, Finset.affineCombination_eq_linear_combination s v w hs] using heq
  refine ⟨fun o => (a.1 : ℝ) * u o, fun o => mul_nonneg (Nat.cast_nonneg _) (hu o), ?_, ?_⟩
  · change (a.1 : ℝ) * u none + ∑ i, (a.1 : ℝ) * u (some i) = a.1
    rw [← Finset.mul_sum, ← mul_add, ← Fintype.sum_option, hus, mul_one]
  · intro i
    have hi := congrFun huy i
    simp only [Fintype.sum_option, Finset.sum_apply, v, Option.elim, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at hi
    have hx := congrFun hxy i
    rw [← hi] at hx
    nlinarith

private theorem cone_of_coefficients {d : ℕ} (q : Fin d → ℕ)
    (a : ℕ × (Fin d → ℤ)) (c : Option (Fin d) → ℝ) (hc : ∀ i, 0 ≤ c i)
    (ht : c none + ∑ i, c (some i) = a.1)
    (hx : ∀ i, (a.2 i : ℝ) = c (some i) - (q i : ℝ) * c none) :
    IsConeLatticePoint (weightedSimplex q) a := by
  classical
  rcases Nat.eq_zero_or_pos a.1 with h | h
  · refine ⟨fun i => -(q i : ℝ), subset_convexHull ℝ _ (Or.inr rfl), ?_⟩
    funext i
    have hs : ∑ o, c o = 0 := by simpa [Fintype.sum_option, h] using ht
    have hz : ∀ o, c o = 0 := fun o =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hc o)).mp hs o (Finset.mem_univ o)
    simp [hx, hz, h]
  · have hpos : (0 : ℝ) < a.1 := by exact_mod_cast h
    let v : Option (Fin d) → Fin d → ℝ :=
      fun o => Option.elim o (fun i => -(q i : ℝ)) (fun i => Pi.single i 1)
    let y : Fin d → ℝ := fun i => (a.2 i : ℝ) / a.1
    have hy : y ∈ weightedSimplex q := by
      refine mem_convexHull_of_exists_fintype (fun o => c o / a.1) v
        (fun o => div_nonneg (hc o) hpos.le) ?_ ?_ ?_
      · rw [← Finset.sum_div, Fintype.sum_option, ht, div_self hpos.ne']
      · intro o
        cases o with
        | none => exact Or.inr rfl
        | some i => exact Or.inl ⟨i, rfl⟩
      · funext i
        simp only [Fintype.sum_option, Finset.sum_apply, v, Option.elim, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        dsimp [y]
        rw [hx i]
        ring
    refine ⟨y, hy, ?_⟩
    funext i
    exact (mul_div_cancel₀ _ hpos.ne').symm

private theorem sum_almostIDPWeights (n : ℕ) (hn : 1 ≤ n) :
    ∑ i, almostIDPWeights n i = 30 * n - 1 := by
  have h := almostIDPWeights_eq_reflexiveStabilization n hn
  have hl := congrArg List.length h
  have hs := congrArg List.sum h
  simp only [List.length_ofFn, reflexiveStabilization, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil] at hl
  simp only [List.sum_ofFn, reflexiveStabilization, List.sum_append,
    List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul, mul_one] at hs
  omega

private theorem cone_normal_form {d : ℕ} (q : Fin d → ℕ)
    (a : ℕ × (Fin d → ℤ)) (ha : IsConeLatticePoint (weightedSimplex q) a) :
    ∃ (l : ℤ) (m : Fin d → ℤ) (b : ℤ) (u : ℝ),
      0 ≤ l ∧ (∀ i, 0 ≤ m i) ∧ 0 ≤ b ∧ b < 1 + ∑ i, (q i : ℤ) ∧
      0 ≤ u ∧ u < 1 ∧ (b : ℝ) = (1 + ∑ i, (q i : ℝ)) * u ∧
      (a.1 : ℤ) = l + ∑ i, m i + (b - ∑ i, ⌊(q i : ℝ) * u⌋) ∧
      0 ≤ b - ∑ i, ⌊(q i : ℝ) * u⌋ ∧
      ∀ i, a.2 i = m i - (q i : ℤ) * l - ⌊(q i : ℝ) * u⌋ := by
  classical
  obtain ⟨c, hc, ht, hx⟩ := cone_coefficients q a ha
  let l := ⌊c none⌋
  let m : Fin d → ℤ := fun i => ⌊c (some i)⌋
  let u : ℝ := c none - l
  let N : ℤ := 1 + ∑ i, (q i : ℤ)
  let b : ℤ := a.1 - ∑ i, a.2 i - N * l
  have hl : 0 ≤ l := Int.floor_nonneg.mpr (hc none)
  have hm : ∀ i, 0 ≤ m i := fun i => Int.floor_nonneg.mpr (hc (some i))
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le (c none))
  have hu1 : u < 1 := Int.fract_lt_one (c none)
  have hNpos : (0 : ℝ) < N := by
    dsimp [N]
    push_cast
    have hQ : 0 ≤ ∑ i, (q i : ℝ) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    linarith
  have hsum := congrArg (fun x : Fin d → ℝ => ∑ i, x i) (funext hx)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hb : (b : ℝ) = (N : ℝ) * u := by
    dsimp [b, u]
    push_cast
    dsimp [N]
    push_cast
    nlinarith
  have hb0 : 0 ≤ b := by exact_mod_cast (hb ▸ mul_nonneg hNpos.le hu)
  have hbN : b < N := by
    have : (b : ℝ) < N := by rw [hb]; nlinarith
    exact_mod_cast this
  have hmi : ∀ i, m i = a.2 i + (q i : ℤ) * l + ⌊(q i : ℝ) * u⌋ := by
    intro i
    have hi : c (some i) = (q i : ℝ) * u + (a.2 i + (q i : ℤ) * l : ℤ) := by
      push_cast
      dsimp [u]
      linarith [hx i]
    dsimp [m]
    rw [hi, Int.floor_add_intCast]
    ring
  have hms := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hmi i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hms
  have heq : (a.1 : ℤ) = l + ∑ i, m i + (b - ∑ i, ⌊(q i : ℝ) * u⌋) := by
    dsimp [b, N]
    nlinarith
  have hk0 : 0 ≤ b - ∑ i, ⌊(q i : ℝ) * u⌋ := by
    have hnonneg : 0 ≤ (a.1 : ℝ) - l - ∑ i, (m i : ℝ) := by
      have hmle : ∑ i, (m i : ℝ) ≤ ∑ i, c (some i) :=
        Finset.sum_le_sum (fun i _ => Int.floor_le (c (some i)))
      have hlle := Int.floor_le (c none)
      linarith
    have hi : 0 ≤ (a.1 : ℤ) - l - ∑ i, m i := by exact_mod_cast hnonneg
    omega
  refine ⟨l, m, b, u, hl, hm, hb0, hbN, hu, hu1, ?_, heq, hk0, ?_⟩
  · simpa [N] using hb
  · intro i
    linarith [hmi i]

private def tailVector (n : ℕ) (t : Fin 3 → ℤ) : Fin (2 * n + 2) → ℤ := fun i =>
  if i.val < 2 * n - 1 then 0
  else if i.val = 2 * n - 1 then t 0
  else if i.val = 2 * n then t 1
  else t 2

private theorem sum_tailVector (n : ℕ) (hn : 1 ≤ n) (t : Fin 3 → ℤ) :
    ∑ i, tailVector n t i = t 0 + t 1 + t 2 := by
  classical
  let a : Fin (2 * n + 2) := ⟨2 * n - 1, by omega⟩
  let b : Fin (2 * n + 2) := ⟨2 * n, by omega⟩
  let c : Fin (2 * n + 2) := ⟨2 * n + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hs : ∑ i ∈ ({a, b, c} : Finset _), tailVector n t i = ∑ i, tailVector n t i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hi' : i.val < 2 * n - 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have ha : i.val ≠ a.val := fun h => hi.1 (Fin.ext h)
      have hb : i.val ≠ b.val := fun h => hi.2.1 (Fin.ext h)
      have hc : i.val ≠ c.val := fun h => hi.2.2 (Fin.ext h)
      dsimp [a, b, c] at ha hb hc
      omega
    simp [tailVector, hi']
  rw [← hs]
  have hba : ¬ 2 * n < 2 * n - 1 := by omega
  have hca : ¬ 2 * n + 1 < 2 * n - 1 := by omega
  have hbe : 2 * n ≠ 2 * n - 1 := by omega
  have hce : 2 * n + 1 ≠ 2 * n - 1 := by omega
  simp [tailVector, a, b, c, hab, hac, hbc, hba, hca, hbe, hce, add_assoc]

private theorem almostIDP_floor_tail (n : ℕ) (b : ℤ) (u : ℝ)
    (hu : 0 ≤ u) (hu1 : u < 1) (hb : (b : ℝ) = 30 * n * u) :
    (fun i => ⌊(almostIDPWeights n i : ℝ) * u⌋) =
      tailVector n ![b / 10, b / 3, b / 2] := by
  funext i
  by_cases hi : i.val < 2 * n - 1
  · simp only [almostIDPWeights, tailVector, ite_eq_left hi, Nat.cast_one, one_mul]
    exact Int.floor_eq_iff.mpr (by simpa using And.intro hu hu1)
  · by_cases h0 : i.val = 2 * n - 1
    · simp only [almostIDPWeights, tailVector, ite_eq_right hi, ite_eq_left h0, Nat.cast_mul,
        Nat.cast_ofNat, Matrix.cons_val_zero]
      have h : (3 : ℝ) * n * u = (b : ℝ) / 10 := by linarith
      rw [h]
      change ⌊(b : ℝ) / (10 : ℕ)⌋ = b / 10
      rw [Int.floor_div_natCast, Int.floor_intCast]
      norm_num
    · by_cases h1 : i.val = 2 * n
      · simp only [almostIDPWeights, tailVector, ite_eq_right hi, ite_eq_right h0, ite_eq_left h1,
          Nat.cast_mul, Nat.cast_ofNat, Matrix.cons_val_one, Matrix.cons_val_zero]
        have h : (10 : ℝ) * n * u = (b : ℝ) / 3 := by linarith
        rw [h]
        change ⌊(b : ℝ) / (3 : ℕ)⌋ = b / 3
        rw [Int.floor_div_natCast, Int.floor_intCast]
        norm_num
      · simp only [almostIDPWeights, tailVector, ite_eq_right hi, ite_eq_right h0, ite_eq_right h1,
          Nat.cast_mul, Nat.cast_ofNat, Matrix.cons_val_two, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail]
        have h : (15 : ℝ) * n * u = (b : ℝ) / 2 := by linarith
        rw [h]
        change ⌊(b : ℝ) / (2 : ℕ)⌋ = b / 2
        rw [Int.floor_div_natCast, Int.floor_intCast]
        norm_num

private def residualColumn (n : ℕ) (b : ℤ) : ℕ × (Fin (2 * n + 2) → ℤ) :=
  ((b - b / 10 - b / 3 - b / 2).toNat, tailVector n ![-(b / 10), -(b / 3), -(b / 2)])

private theorem residual_height_nonneg (b : ℤ) (hb : 0 ≤ b) :
    0 ≤ b - b / 10 - b / 3 - b / 2 := by omega

private theorem residual_isCone (n : ℕ) (hn : 1 ≤ n) (b : ℤ) (hb : 0 ≤ b) :
    IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) (residualColumn n b) := by
  classical
  let a := residualColumn n b
  let u : ℝ := (b : ℝ) / (30 * n)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu : 0 ≤ u := div_nonneg (by exact_mod_cast hb) (by positivity)
  have hub : (b : ℝ) = 30 * n * u := by
    dsimp [u]
    field_simp
  have hQ : 1 + ∑ i, (almostIDPWeights n i : ℝ) = 30 * n := by
    have h : 1 + ∑ i, almostIDPWeights n i = 30 * n := by
      rw [sum_almostIDPWeights n hn]
      omega
    exact_mod_cast h
  have hdiv (k : ℕ) (hk : k ≠ 0) : ((b / k : ℤ) : ℝ) ≤ (b : ℝ) / k := by
    have h := Int.floor_le ((b : ℝ) / (k : ℕ))
    rw [Int.floor_div_natCast, Int.floor_intCast] at h
    exact h
  let c : Option (Fin (2 * n + 2)) → ℝ := fun o =>
    Option.elim o u (fun i => (a.2 i : ℝ) + (almostIDPWeights n i : ℝ) * u)
  apply cone_of_coefficients (almostIDPWeights n) a c
  · intro o
    cases o with
    | none => exact hu
    | some i =>
      dsimp [c, a, residualColumn, tailVector]
      by_cases hi : i.val < 2 * n - 1
      · simp only [ite_eq_left hi, almostIDPWeights, Nat.cast_one, Int.cast_zero, zero_add,
          one_mul]
        exact hu
      · by_cases h0 : i.val = 2 * n - 1
        · simp only [ite_eq_right hi, ite_eq_left h0, almostIDPWeights,
            Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
          have h := hdiv 10 (by decide)
          norm_num at h
          linarith
        · by_cases h1 : i.val = 2 * n
          · simp only [ite_eq_right hi, ite_eq_right h0, ite_eq_left h1, almostIDPWeights,
              Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
            have h := hdiv 3 (by decide)
            norm_num at h
            linarith
          · simp only [ite_eq_right hi, ite_eq_right h0, ite_eq_right h1, almostIDPWeights,
              Int.cast_neg, Nat.cast_mul, Nat.cast_ofNat]
            have h := hdiv 2 (by decide)
            norm_num at h
            linarith
  · dsimp [c]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have hs : ∑ i, (a.2 i : ℝ) = -((b / 10 : ℤ) : ℝ) - (b / 3 : ℤ) - (b / 2 : ℤ) := by
      have h := sum_tailVector n hn ![-(b / 10), -(b / 3), -(b / 2)]
      dsimp [a, residualColumn]
      exact_mod_cast h
    rw [hs]
    have hk : (a.1 : ℝ) = (b : ℝ) - (b / 10 : ℤ) - (b / 3 : ℤ) - (b / 2 : ℤ) := by
      dsimp [a, residualColumn]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (residual_height_nonneg b hb)]
      push_cast
      rfl
    rw [hk]
    nlinarith
  · intro i
    dsimp [c]
    ring

private theorem exceptional_as_residual (n : ℕ) (j : Fin 9) :
    exceptionalHilbertColumn n j =
      residualColumn n (![1, 2, 3, 4, 6, 10, 12, 21, 30] j) := by
  fin_cases j <;> rfl

private theorem exceptional_isCone (n : ℕ) (hn : 1 ≤ n) (j : Fin 9) :
    IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) (exceptionalHilbertColumn n j) := by
  rw [exceptional_as_residual]
  apply residual_isCone n hn
  fin_cases j <;> norm_num

private theorem cone_add {d : ℕ} (q : Fin d → ℕ) (a b : ℕ × (Fin d → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex q) a)
    (hb : IsConeLatticePoint (weightedSimplex q) b) :
    IsConeLatticePoint (weightedSimplex q) (a + b) := by
  obtain ⟨c, hc, ht, hx⟩ := cone_coefficients q a ha
  obtain ⟨e, he, hs, hy⟩ := cone_coefficients q b hb
  apply cone_of_coefficients q (a + b) (c + e)
  · intro i
    exact add_nonneg (hc i) (he i)
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Prod.fst_add, Nat.cast_add]
    linarith
  · intro i
    simp only [Prod.snd_add, Pi.add_apply, Int.cast_add]
    rw [hx i, hy i]
    ring

private def vertexCombination {d : ℕ} (q : Fin d → ℕ) (l : ℕ) (m : Fin d → ℕ) :
    ℕ × (Fin d → ℤ) := (l + ∑ i, m i, fun i => (m i : ℤ) - (q i : ℤ) * l)

private theorem vertexCombination_isCone {d : ℕ} (q : Fin d → ℕ) (l : ℕ) (m : Fin d → ℕ) :
    IsConeLatticePoint (weightedSimplex q) (vertexCombination q l m) := by
  apply cone_of_coefficients q _ (fun o => Option.elim o (l : ℝ) (fun i => (m i : ℝ)))
  · intro o
    cases o <;> exact Nat.cast_nonneg _
  · simp [vertexCombination]
  · intro i
    simp [vertexCombination]

private theorem cone_decomposition (n : ℕ) (hn : 1 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a) :
    ∃ (l : ℕ) (m : Fin (2 * n + 2) → ℕ) (b : ℤ), 0 ≤ b ∧ b < 30 * n ∧
      a = vertexCombination (almostIDPWeights n) l m + residualColumn n b := by
  obtain ⟨l, m, b, u, hl, hm, hb, hbN, hu, hu1, hub, ht, hk, hx⟩ :=
    cone_normal_form (almostIDPWeights n) a ha
  have hN : 1 + ∑ i, (almostIDPWeights n i : ℤ) = 30 * n := by
    have h : 1 + ∑ i, almostIDPWeights n i = 30 * n := by
      rw [sum_almostIDPWeights n hn]
      omega
    exact_mod_cast h
  rw [hN] at hbN
  have hNr : 1 + ∑ i, (almostIDPWeights n i : ℝ) = 30 * n := by exact_mod_cast hN
  rw [hNr] at hub
  have hf := almostIDP_floor_tail n b u hu hu1 hub
  have hfs := congrArg (fun f : Fin (2 * n + 2) → ℤ => ∑ i, f i) hf
  rw [sum_tailVector n hn] at hfs
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hfs
  rw [hfs] at ht hk
  refine ⟨l.toNat, fun i => (m i).toNat, b, hb, hbN, ?_⟩
  apply Prod.ext
  · apply Nat.cast_injective (R := ℤ)
    simp only [Prod.fst_add, vertexCombination, residualColumn, Nat.cast_add,
      Nat.cast_sum, Int.toNat_of_nonneg hl, Int.toNat_of_nonneg (residual_height_nonneg b hb)]
    simp only [Int.toNat_of_nonneg (hm _)]
    omega
  · funext i
    have hfi := congrFun hf i
    have hneg : tailVector n ![-(b / 10), -(b / 3), -(b / 2)] i =
        -tailVector n ![b / 10, b / 3, b / 2] i := by
      dsimp [tailVector]
      split_ifs <;> simp
    simp only [Prod.snd_add, Pi.add_apply, vertexCombination, residualColumn,
      Int.toNat_of_nonneg hl, Int.toNat_of_nonneg (hm i), hneg]
    rw [← hfi]
    linarith [hx i]

private theorem vertexCombination_add {d : ℕ} (q : Fin d → ℕ) (l k : ℕ)
    (m e : Fin d → ℕ) :
    vertexCombination q (l + k) (m + e) = vertexCombination q l m + vertexCombination q k e := by
  apply Prod.ext
  · simp [vertexCombination, Finset.sum_add_distrib, add_comm, add_left_comm]
  · funext i
    simp only [vertexCombination, Prod.snd_add, Pi.add_apply, Nat.cast_add]
    ring

private theorem vertexCombination_split {d : ℕ} (q : Fin d → ℕ) (l : ℕ) (m : Fin d → ℕ)
    (h : vertexCombination q l m ≠ 0) :
    ∃ v ∈ homogenizedWeightedVertices q, ∃ c,
      IsConeLatticePoint (weightedSimplex q) c ∧ vertexCombination q l m = v + c := by
  classical
  by_cases hl : l = 0
  · subst l
    have hm : ∃ i, m i ≠ 0 := by
      by_contra h'
      push Not at h'
      have hm0 : m = 0 := funext h'
      exact h (by simp [vertexCombination, hm0]; rfl)
    obtain ⟨i, hi⟩ := hm
    let e : Fin d → ℕ := m - Pi.single i 1
    have he : m = Pi.single i 1 + e := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, e]
        omega
      · simp [e, hji]
    have hv : vertexCombination q 0 (Pi.single i 1) = (1, Pi.single i (1 : ℤ)) := by
      apply Prod.ext
      · simp [vertexCombination]
      · funext j
        simp [vertexCombination, Pi.single_apply]
    refine ⟨(1, Pi.single i (1 : ℤ)), Or.inr ⟨i, rfl⟩, vertexCombination q 0 e,
      vertexCombination_isCone q 0 e, ?_⟩
    rw [he, ← hv, ← vertexCombination_add]
  · have hl' : l = 1 + (l - 1) := by omega
    have hv : vertexCombination q 1 0 = (1, fun i => -(q i : ℤ)) := by
      simp [vertexCombination]
    refine ⟨(1, fun i => -(q i : ℤ)), Or.inl rfl, vertexCombination q (l - 1) m,
      vertexCombination_isCone q (l - 1) m, ?_⟩
    rw [← hv, ← vertexCombination_add]
    simp only [zero_add]
    rw [← hl']

private theorem residual_height_pos (b : ℤ) (hb : 0 < b) :
    0 < b - b / 10 - b / 3 - b / 2 := by omega

private theorem residual_ne_zero (n : ℕ) (b : ℤ) (hb : 0 < b) : residualColumn n b ≠ 0 := by
  intro h
  have hh := congrArg Prod.fst h
  have hp := residual_height_pos b hb
  dsimp [residualColumn] at hh
  omega

private theorem residual_sub_thirty (n : ℕ) (b : ℤ) (hb : 30 ≤ b) :
    residualColumn n b = residualColumn n 30 + residualColumn n (b - 30) := by
  have h10 : b / 10 = 3 + (b - 30) / 10 := by omega
  have h3 : b / 3 = 10 + (b - 30) / 3 := by omega
  have h2 : b / 2 = 15 + (b - 30) / 2 := by omega
  apply Prod.ext
  · dsimp [residualColumn]
    have h := residual_height_nonneg (b - 30) (by omega)
    omega
  · funext i
    dsimp [residualColumn, tailVector]
    split_ifs <;> norm_num <;> omega

private theorem residual_add (n : ℕ) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h10 : (r + s) / 10 = r / 10 + s / 10)
    (h3 : (r + s) / 3 = r / 3 + s / 3) (h2 : (r + s) / 2 = r / 2 + s / 2) :
    residualColumn n (r + s) = residualColumn n r + residualColumn n s := by
  apply Prod.ext
  · dsimp [residualColumn]
    have heq : r + s - (r + s) / 10 - (r + s) / 3 - (r + s) / 2 =
        (r - r / 10 - r / 3 - r / 2) + (s - s / 10 - s / 3 - s / 2) := by
      rw [h10, h3, h2]
      ring
    rw [heq, Int.toNat_add (residual_height_nonneg r hr) (residual_height_nonneg s hs)]
  · funext i
    dsimp [residualColumn, tailVector]
    split_ifs <;> linarith

private theorem residual_small_split (n : ℕ) (b : ℤ) (hb : 0 < b) (hb30 : b < 30)
    (h1 : b ≠ 1) (h2 : b ≠ 2) (h3 : b ≠ 3) (h4 : b ≠ 4) (h6 : b ≠ 6)
    (h10 : b ≠ 10) (h12 : b ≠ 12) (h21 : b ≠ 21) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧
      residualColumn n b = residualColumn n r + residualColumn n s := by
  interval_cases b <;> norm_num at *
  · exact ⟨1, by decide, 4, by decide,
      residual_add n 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 6, by decide,
      residual_add n 1 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨2, by decide, 6, by decide,
      residual_add n 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨3, by decide, 6, by decide,
      residual_add n 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 10, by decide,
      residual_add n 1 10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 12, by decide,
      residual_add n 1 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨2, by decide, 12, by decide,
      residual_add n 2 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨3, by decide, 12, by decide,
      residual_add n 3 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨4, by decide, 12, by decide,
      residual_add n 4 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 16, by decide,
      residual_add n 1 16 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨6, by decide, 12, by decide,
      residual_add n 6 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 18, by decide,
      residual_add n 1 18 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨10, by decide, 10, by decide,
      residual_add n 10 10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨10, by decide, 12, by decide,
      residual_add n 10 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 22, by decide,
      residual_add n 1 22 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨12, by decide, 12, by decide,
      residual_add n 12 12 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 24, by decide,
      residual_add n 1 24 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨2, by decide, 24, by decide,
      residual_add n 2 24 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨3, by decide, 24, by decide,
      residual_add n 3 24 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨4, by decide, 24, by decide,
      residual_add n 4 24 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · exact ⟨1, by decide, 28, by decide,
      residual_add n 1 28 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem residual_hilbert_mem (n : ℕ) (hn : 1 ≤ n) (b : ℤ) (hb : 0 ≤ b)
    (ha : IsHilbertBasisElement (weightedSimplex (almostIDPWeights n)) (residualColumn n b)) :
    residualColumn n b ∈ Set.range (exceptionalHilbertColumn n) := by
  have hp : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst b
    exact ha.2.1 (by
      apply Prod.ext
      · rfl
      · funext i
        simp [residualColumn, tailVector])
  by_cases hb30 : 30 ≤ b
  · have hd := ha.2.2 (residualColumn n 30) (residualColumn n (b - 30))
      (residual_isCone n hn 30 (by norm_num)) (residual_isCone n hn (b - 30) (by omega))
      (residual_sub_thirty n b hb30)
    rcases hd with h | h
    · exact False.elim (residual_ne_zero n 30 (by norm_num) h)
    · have hb0 : b = 30 := by
        by_contra h'
        exact residual_ne_zero n (b - 30) (by omega) h
      subst b
      exact ⟨8, exceptional_as_residual n 8⟩
  · by_cases h1 : b = 1
    · subst b; exact ⟨0, exceptional_as_residual n 0⟩
    by_cases h2 : b = 2
    · subst b; exact ⟨1, exceptional_as_residual n 1⟩
    by_cases h3 : b = 3
    · subst b; exact ⟨2, exceptional_as_residual n 2⟩
    by_cases h4 : b = 4
    · subst b; exact ⟨3, exceptional_as_residual n 3⟩
    by_cases h6 : b = 6
    · subst b; exact ⟨4, exceptional_as_residual n 4⟩
    by_cases h10 : b = 10
    · subst b; exact ⟨5, exceptional_as_residual n 5⟩
    by_cases h12 : b = 12
    · subst b; exact ⟨6, exceptional_as_residual n 6⟩
    by_cases h21 : b = 21
    · subst b; exact ⟨7, exceptional_as_residual n 7⟩
    obtain ⟨r, s, hr, hs, hsplit⟩ := residual_small_split n b hp (by omega)
      h1 h2 h3 h4 h6 h10 h12 h21
    have hd := ha.2.2 (residualColumn n r) (residualColumn n s)
      (residual_isCone n hn r hr.le) (residual_isCone n hn s hs.le) hsplit
    exact False.elim (hd.elim (residual_ne_zero n r hr) (residual_ne_zero n s hs))

private theorem hilbert_subset_candidates (n : ℕ) (hn : 1 ≤ n) :
    hilbertBasis (weightedSimplex (almostIDPWeights n)) ⊆
      homogenizedWeightedVertices (almostIDPWeights n) ∪
        Set.range (exceptionalHilbertColumn n) := by
  intro a ha
  obtain ⟨l, m, b, hb, _, heq⟩ := cone_decomposition n hn a ha.1
  by_cases hv : vertexCombination (almostIDPWeights n) l m = 0
  · rw [hv, zero_add] at heq
    subst a
    exact Or.inr (residual_hilbert_mem n hn b hb ha)
  · obtain ⟨v, hv, c, hc, hsplit⟩ := vertexCombination_split (almostIDPWeights n) l m hv
    have hc' := cone_add (almostIDPWeights n) c (residualColumn n b) hc
      (residual_isCone n hn b hb)
    have heq' : a = v + (c + residualColumn n b) := by rw [heq, hsplit, add_assoc]
    have hv' := vertices_hilbert (almostIDPWeights n) hv
    have hd := ha.2.2 v (c + residualColumn n b) hv'.1 hc' heq'
    rcases hd with h | h
    · exact False.elim (hv'.2.1 h)
    · rw [h, add_zero] at heq'
      exact Or.inl (heq' ▸ hv)

private theorem height_one_types (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a) (ht : a.1 = 1) :
    a = (1, fun i => -(almostIDPWeights n i : ℤ)) ∨
      (∃ i, a = (1, Pi.single i (1 : ℤ))) ∨
      ∃ j : Fin 9, j.val < 7 ∧ a = exceptionalHilbertColumn n j := by
  have hx : IsLatticePoint (weightedSimplex (almostIDPWeights n)) a.2 := by
    simpa [IsConeLatticePoint, ht, polytopeDilate_one] using ha
  have hh : IsHilbertBasisElement (weightedSimplex (almostIDPWeights n)) a := by
    have heq : a = (1, a.2) := Prod.ext ht rfl
    rw [heq]
    exact height_one_hilbert _ _ hx
  rcases hilbert_subset_candidates n (by omega) hh with h | ⟨j, hj⟩
  · rcases h with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
  · have hh := congrArg Prod.fst hj
    have hj7 : j.val < 7 := by
      by_contra h
      simp [exceptionalHilbertColumn, h, ht] at hh
    exact Or.inr (Or.inr ⟨j, hj7, hj.symm⟩)

private theorem height_one_first_two_bound (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a) (ht : a.1 = 1) :
    a.2 0 + a.2 1 ≤ 1 := by
  have h0 : 0 < 2 * n - 1 := by omega
  have h1 : 1 < 2 * n - 1 := by omega
  have hdim : 1 < 2 * n + 2 := by omega
  rcases height_one_types n hn a ha ht with rfl | ⟨i, rfl⟩ | ⟨j, _, rfl⟩
  · norm_num [almostIDPWeights, h0, h1, Nat.mod_eq_of_lt hdim]
  · by_cases hi0 : i = 0
    · subst i
      simp
    · by_cases hi1 : i = 1
      · subst i
        simp
      · simp [Ne.symm hi0, Ne.symm hi1]
  · simp [exceptionalHilbertColumn, h0, h1, Nat.mod_eq_of_lt hdim]

private theorem height_one_tail_bound (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a) (ht : a.1 = 1)
    (hneg : a ≠ (1, fun i => -(almostIDPWeights n i : ℤ))) :
    -1 ≤ a.2 ⟨2 * n - 1, by omega⟩ := by
  rcases height_one_types n hn a ha ht with h | ⟨i, rfl⟩ | ⟨j, hj7, rfl⟩
  · exact False.elim (hneg h)
  · simp only [Pi.single_apply]
    split_ifs <;> norm_num
  · fin_cases j <;> norm_num [exceptionalHilbertColumn] at *

private theorem height_one_tail_eq_neg_one (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a) (ht : a.1 = 1)
    (hneg : a ≠ (1, fun i => -(almostIDPWeights n i : ℤ)))
    (hx : a.2 ⟨2 * n - 1, by omega⟩ = -1) :
    a = exceptionalHilbertColumn n 5 ∨ a = exceptionalHilbertColumn n 6 := by
  rcases height_one_types n hn a ha ht with h | ⟨i, rfl⟩ | ⟨j, hj7, rfl⟩
  · exact False.elim (hneg h)
  · simp only [Pi.single_apply] at hx
    split_ifs at hx
  · fin_cases j <;> simp [exceptionalHilbertColumn] at hj7 hx ⊢

private theorem height_two_decomposition (n : ℕ) (hn : 2 ≤ n) (j : Fin 9) (hj : 7 ≤ j.val)
    (b c : ℕ × (Fin (2 * n + 2) → ℤ))
    (hb : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) b)
    (hc : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) c)
    (heq : exceptionalHilbertColumn n j = b + c) : b = 0 ∨ c = 0 := by
  by_cases hb0 : b.1 = 0
  · exact Or.inl (cone_eq_zero_of_height_eq_zero _ b hb hb0)
  by_cases hc0 : c.1 = 0
  · exact Or.inr (cone_eq_zero_of_height_eq_zero _ c hc hc0)
  have ht : b.1 + c.1 = 2 := by
    have hh := congrArg Prod.fst heq
    simpa [exceptionalHilbertColumn, show ¬ j.val < 7 by omega] using hh.symm
  have hbt : b.1 = 1 := by omega
  have hct : c.1 = 1 := by omega
  have h0 : 0 < 2 * n - 1 := by omega
  have h1 : 1 < 2 * n - 1 := by omega
  have hdim : 1 < 2 * n + 2 := by omega
  have he : b.2 0 + b.2 1 + (c.2 0 + c.2 1) = 0 := by
    have hh := congrArg (fun a => a.2 0 + a.2 1) heq
    simp [exceptionalHilbertColumn, h0, h1, Nat.mod_eq_of_lt hdim] at hh
    linarith
  have hbneg : b ≠ (1, fun i => -(almostIDPWeights n i : ℤ)) := by
    intro h
    have hbound := height_one_first_two_bound n hn c hc hct
    rw [h] at he
    norm_num [almostIDPWeights, h0, h1, Nat.mod_eq_of_lt hdim] at he
    omega
  have hcneg : c ≠ (1, fun i => -(almostIDPWeights n i : ℤ)) := by
    intro h
    have hbound := height_one_first_two_bound n hn b hb hbt
    rw [h] at he
    norm_num [almostIDPWeights, h0, h1, Nat.mod_eq_of_lt hdim] at he
    omega
  have hba := height_one_tail_bound n hn b hb hbt hbneg
  have hca := height_one_tail_bound n hn c hc hct hcneg
  have htail := congrArg (fun a => a.2 ⟨2 * n - 1, by omega⟩) heq
  have hj8 : j.val = 7 ∨ j.val = 8 := by omega
  rcases hj8 with hj7 | hj8
  · have hjeq : j = 7 := Fin.ext hj7
    subst j
    have hbj : b.2 ⟨2 * n - 1, by omega⟩ = -1 := by
      simp [exceptionalHilbertColumn] at htail
      omega
    have hcj : c.2 ⟨2 * n - 1, by omega⟩ = -1 := by
      simp [exceptionalHilbertColumn] at htail
      omega
    have hbtype := height_one_tail_eq_neg_one n hn b hb hbt hbneg hbj
    have hctype := height_one_tail_eq_neg_one n hn c hc hct hcneg hcj
    have hlast := congrArg (fun a => a.2 ⟨2 * n, by omega⟩ +
      a.2 ⟨2 * n + 1, by omega⟩) heq
    rcases hbtype with rfl | rfl <;> rcases hctype with rfl | rfl
      <;> simp [exceptionalHilbertColumn] at hlast <;> omega
  · have hjeq : j = 8 := Fin.ext hj8
    subst j
    simp [exceptionalHilbertColumn] at htail
    omega

private theorem exceptional_hilbert (n : ℕ) (hn : 2 ≤ n) (j : Fin 9) :
    IsHilbertBasisElement (weightedSimplex (almostIDPWeights n))
      (exceptionalHilbertColumn n j) := by
  by_cases hj : j.val < 7
  · have ht : (exceptionalHilbertColumn n j).1 = 1 := by simp [exceptionalHilbertColumn, hj]
    have ha := exceptional_isCone n (by omega) j
    have hx : IsLatticePoint (weightedSimplex (almostIDPWeights n))
        (exceptionalHilbertColumn n j).2 := by
      simpa [IsConeLatticePoint, ht, polytopeDilate_one] using ha
    have heq : exceptionalHilbertColumn n j = (1, (exceptionalHilbertColumn n j).2) :=
      Prod.ext ht rfl
    rw [heq]
    exact height_one_hilbert _ _ hx
  · refine ⟨exceptional_isCone n (by omega) j, ?_, ?_⟩
    · intro h
      have ht := congrArg Prod.fst h
      simp [exceptionalHilbertColumn, hj] at ht
    · exact height_two_decomposition n hn j (by omega)

/-- **Hilbert basis of $\Delta_{(1,q(n))}$.** Let $n \ge 2$ and let
$q(n) = (1^{2n-1}, 3n, 10n, 15n)$, that is, $2n - 1$ ones followed by $3n$, $10n$, $15n$. Write
lattice points of the cone over the weighted projective simplex
$\Delta_{(1,q(n))} \subseteq \mathbb{R}^{2n+2}$ as pairs $(k, w)$ with height $k \in \mathbb{N}$
and $w \in \mathbb{Z}^{2n+2}$. The Hilbert basis of this cone is exactly the set of homogenized
vertices, namely $(1, e_i)$ for each standard basis vector $e_i$ and $(1, -q(n))$, together with
nine further points $(k, w)$ in which $w$ vanishes outside its last three coordinates. Their last
three coordinates are $(0,0,0)$, $(0,0,-1)$, $(0,-1,-1)$, $(0,-1,-2)$, $(0,-2,-3)$, $(-1,-3,-5)$
and $(-1,-4,-6)$ at height $k = 1$, and $(-2,-7,-10)$ and $(-3,-10,-15)$ at height $k = 2$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public theorem almostIDP_hilbertBasis (n : ℕ) (hn : 2 ≤ n) :
    hilbertBasis (weightedSimplex (almostIDPWeights n)) =
      homogenizedWeightedVertices (almostIDPWeights n) ∪
        Set.range (exceptionalHilbertColumn n)
    := by
  apply Set.Subset.antisymm (hilbert_subset_candidates n (by omega))
  rintro a (h | ⟨j, rfl⟩)
  · exact vertices_hilbert (almostIDPWeights n) h
  · exact exceptional_hilbert n hn j

end

end MetaMathlibExt
