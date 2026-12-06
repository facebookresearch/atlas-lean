/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.PiLex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Mykkeltveit's minimum decycling set and its linear-time membership test

The complete de Bruijn graph of order $k$ over the alphabet $\{0, \dots, \sigma - 1\}$ has the words
`x : Fin k → Fin σ` as nodes and an arc from $x = x_0 \cdots x_{k-1}$ to every
$x_1 \cdots x_{k-1} a$. A decycling set meets every closed walk, and the rotation orbits
`MetaMathlibExt.tupleRotationOrbit`, the pure cycles, are closed walks. Mykkeltveit's set $D_k$
takes from each pure cycle the positive word $x$, $I(x) > 0$, whose clockwise rotation
$x' = x_{k-1} x_0 \cdots x_{k-2}$ has $I(x') \le 0$, where $I$ is the imaginary part of the
Mykkeltveit embedding, and from a pure cycle on which $I$ vanishes its lexicographically smallest
word. Algorithm 1 of Pellow et al. decides membership in $D_k$ from $I(x)$, $I(x')$ and a scan over
the doubled word.

Everything that rotates words assumes $k \ne 0$, through the instance `NeZero k`; the alphabet size
`σ` is arbitrary.

## Main definitions

* `DeBruijnAdj`, `IsClosedWalk`, `IsDecyclingSet`, `IsMinimumDecyclingSet`: arcs, closed walks,
  decycling sets and minimum decycling sets of the complete de Bruijn graph.
* `embeddingRe`, `embeddingIm`, `embedding`: the Mykkeltveit embedding $M(x) = (R(x), I(x))$.
* `rotateRight`: the clockwise rotation $x'$.
* `mykkeltveitSet σ k`: Mykkeltveit's set $D_k$.
* `scanStep`, `scanLoop`, `lexScan`: the least-rotation scan of lines 9–15 of Algorithm 1.
* `mdsMembership`, `mdsMembershipCost`: Algorithm 1 and its operation count.

## Main results

* `embedding_rotateRight`: rotating a word turns its embedding by $2\pi / k$.
* `embeddingIm_rotateRight_of_deBruijnAdj`: Lemma 1 of Pellow et al.
* `mykkeltveit_rotation_lemma` and `forall_embeddingIm_eq_zero_of_rotateRight`: Lemma 1 of
  Mykkeltveit (1972) as stated by Pellow et al.
* `mykkeltveitSet_isDecyclingSet`, `existsUnique_mem_orbit_mykkeltveitSet` and
  `mykkeltveitSet_isMinimumDecyclingSet`: $D_k$ is a minimum decycling set with exactly one node per
  pure cycle.
* `IsDecyclingSet.exists_mem_orbit`: every decycling set meets every pure cycle.
* `lexScan_fst_eq_true_iff`, `mdsMembership_eq_true_iff`, `lexScan_snd_le` and
  `mdsMembershipCost_le`: Proposition 1 of Pellow et al., correctness of Algorithm 1 and a bound of
  $2k - 1$ loop iterations and $6k$ operations.

## References

* D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer
  orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161,
  doi:10.1101/gr.277644.123, PMC10538483.
* J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of Combinatorial
  Theory, Series B 13 (1972), 40–45, doi:10.1016/0095-8956(72)90006-8.
-/

namespace Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet

open MetaMathlibExt

variable {σ k : ℕ}

@[expose] public section

/-- **Arc of the complete de Bruijn graph.** For words `x y : Fin k → Fin σ` of length $k$ over the
alphabet $\{0, \dots, \sigma - 1\}$, there is an arc from `x` to `y` when $y_i = x_{i+1}$, that is
`y i = x ⟨i + 1, h⟩`, for every index `i` with `h : i + 1 < k`; so $y = x_1 \cdots x_{k-1} a$ for
the letter $a = y_{k-1}$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Basic definitions (de Bruijn graph of order $k$). -/
def DeBruijnAdj (x y : Fin k → Fin σ) : Prop :=
  ∀ (i : Fin k) (h : (i : ℕ) + 1 < k), y i = x ⟨i + 1, h⟩

/-- **Closed walk in the complete de Bruijn graph.** A closed walk of length `m` is a sequence
`c : ℕ → Fin k → Fin σ` of words with `0 < m`, an arc (`DeBruijnAdj`) from `c j` to `c (j + 1)` for
every `j`, and `c (j + m) = c j` for every `j`; its nodes are `c 0, …, c (m - 1)`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets. -/
def IsClosedWalk (m : ℕ) (c : ℕ → Fin k → Fin σ) : Prop :=
  0 < m ∧ (∀ j, DeBruijnAdj (c j) (c (j + 1))) ∧ ∀ j, c (j + m) = c j

/-- **Decycling set of the de Bruijn graph.** A set `D` of words of length $k$ over `Fin σ` is
decycling when every closed walk `c` of length `m` (`IsClosedWalk m c`) has a node `c j` with
`j < m` in `D`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets. -/
def IsDecyclingSet (D : Set (Fin k → Fin σ)) : Prop :=
  ∀ m c, IsClosedWalk m c → ∃ j < m, c j ∈ D

/-- **Minimum decycling set.** A set `D` of words of length $k$ over `Fin σ` is a minimum decycling
set when it is decycling (`IsDecyclingSet D`) and `D.ncard ≤ D'.ncard` for every decycling set `D'`
of such words.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets. -/
def IsMinimumDecyclingSet (D : Set (Fin k → Fin σ)) : Prop :=
  IsDecyclingSet D ∧ ∀ D' : Set (Fin k → Fin σ), IsDecyclingSet D' → D.ncard ≤ D'.ncard

/-- **Real part of the Mykkeltveit embedding.** For a word `x` of length $k$ over `Fin σ`, with
letters read as the numbers $0, \dots, \sigma - 1$, the real part is
$R(x) = \sum_{i=0}^{k-1} x_i \cos(2\pi i / k)$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (Mykkeltveit embedding), and Figure 1. -/
noncomputable def embeddingRe (x : Fin k → Fin σ) : ℝ :=
  ∑ i : Fin k, ((x i : ℕ) : ℝ) * Real.cos (2 * Real.pi * (i : ℕ) / k)

/-- **Imaginary part of the Mykkeltveit embedding.** For a word `x` of length $k$ over `Fin σ`, with
letters read as the numbers $0, \dots, \sigma - 1$, the imaginary part is
$I(x) = \sum_{i=0}^{k-1} x_i \sin(2\pi i / k)$; the word is positive when $I(x) > 0$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (Mykkeltveit embedding), and Figure 1. -/
noncomputable def embeddingIm (x : Fin k → Fin σ) : ℝ :=
  ∑ i : Fin k, ((x i : ℕ) : ℝ) * Real.sin (2 * Real.pi * (i : ℕ) / k)

/-- **Mykkeltveit embedding.** For a word `x` of length $k$ over `Fin σ`, $M(x) = (R(x), I(x))$, the
pair of `embeddingRe x` and `embeddingIm x`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (Mykkeltveit embedding), and Figure 1. -/
noncomputable def embedding (x : Fin k → Fin σ) : ℝ × ℝ :=
  (embeddingRe x, embeddingIm x)

/-- **Clockwise rotation of a word.** For $k \ne 0$ (the instance `NeZero k`), `rotateRight x` is
the word $x' = x_{k-1} x_0 \cdots x_{k-2}$: its letter at `i` is `x (i - 1)`, with the index
arithmetic of `Fin k`, that is, modulo $k$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, line 3. -/
def rotateRight [NeZero k] (x : Fin k → Fin σ) : Fin k → Fin σ :=
  fun i => x (i - 1)

/-- **Mykkeltveit's decycling set.** For $k \ne 0$, $D_k$ is the set of words `x` of length $k$ over
`Fin σ` such that either $I(x) > 0$ and $I(x') \le 0$ for the rotation $x' =$ `rotateRight x`, or
every rotation `y ∈ tupleRotationOrbit x` has $I(y) = 0$ and `toLex x ≤ toLex y`, that is, `x` is
lexicographically smallest among its rotations, letters compared as numbers.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (the first positive counterclockwise rotation of each
class, and the lexicographically smallest word of a class with all $I(x) = 0$), and the proof of
Proposition 1. -/
def mykkeltveitSet (σ k : ℕ) [NeZero k] : Set (Fin k → Fin σ) :=
  {x | (0 < embeddingIm x ∧ embeddingIm (rotateRight x) ≤ 0) ∨
    ((∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0) ∧
      ∀ y ∈ tupleRotationOrbit x, toLex x ≤ toLex y)}

/- The primitive root of unity. -/
private noncomputable def zeta (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

private noncomputable def weight (x : Fin k → Fin σ) : ℂ :=
  ∑ i : Fin k, ((x i : ℕ) : ℂ) * zeta k ^ (i : ℕ)

private theorem zeta_pow (n : ℕ) :
    zeta k ^ n = Complex.exp (((2 * Real.pi * n / k : ℝ) : ℂ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem zeta_pow_re (n : ℕ) : (zeta k ^ n).re = Real.cos (2 * Real.pi * n / k) := by
  rw [zeta_pow, Complex.exp_ofReal_mul_I_re]

private theorem zeta_pow_im (n : ℕ) : (zeta k ^ n).im = Real.sin (2 * Real.pi * n / k) := by
  rw [zeta_pow, Complex.exp_ofReal_mul_I_im]

private theorem zeta_pow_self [NeZero k] : zeta k ^ k = 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [show (k : ℂ) * (2 * Real.pi * Complex.I / k) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem zeta_pow_mod [NeZero k] (n : ℕ) : zeta k ^ (n % k) = zeta k ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n k, pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]

private theorem weight_re (x : Fin k → Fin σ) : (weight x).re = embeddingRe x := by
  simp [weight, embeddingRe, Complex.re_sum, Complex.mul_re, zeta_pow_re, zeta_pow_im]

private theorem weight_im (x : Fin k → Fin σ) : (weight x).im = embeddingIm x := by
  simp [weight, embeddingIm, Complex.im_sum, Complex.mul_im, zeta_pow_re, zeta_pow_im]

private theorem weight_shift [NeZero k] (x : Fin k → Fin σ) (c : Fin k) :
    weight (fun p => x (p + c)) * zeta k ^ (c : ℕ) = weight x := by
  simp only [weight, Finset.sum_mul]
  calc ∑ p : Fin k, ((x (p + c) : ℕ) : ℂ) * zeta k ^ (p : ℕ) * zeta k ^ (c : ℕ)
      = ∑ p : Fin k, (fun q : Fin k => ((x q : ℕ) : ℂ) * zeta k ^ (q : ℕ))
          (Equiv.addRight c p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Equiv.coe_addRight]
        rw [mul_assoc, ← pow_add, Fin.val_add, zeta_pow_mod]
    _ = _ := Equiv.sum_comp (Equiv.addRight c) (fun q : Fin k => ((x q : ℕ) : ℂ) * zeta k ^ (q : ℕ))

private theorem weight_rotateRight [NeZero k] (x : Fin k → Fin σ) :
    weight (rotateRight x) = zeta k * weight x := by
  have h := weight_shift (rotateRight x) 1
  have hx : (fun p => rotateRight x (p + 1)) = x := funext fun p => by simp [rotateRight]
  rw [hx] at h
  rw [← h, Fin.val_one', zeta_pow_mod, pow_one, mul_comm]

private theorem mem_orbit_iff [NeZero k] {x y : Fin k → Fin σ} :
    y ∈ tupleRotationOrbit x ↔ ∃ c : Fin k, y = fun p => x (p + c) := by
  rw [tupleRotationOrbit_eq_shifts (Nat.pos_of_ne_zero (NeZero.ne k))]
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨⟨m, hm⟩, funext fun p => (h p).trans (congrArg x (Fin.ext (by simp [Fin.val_add])))⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.isLt, fun p => congrArg x (Fin.ext (by simp [Fin.val_add]))⟩

private theorem weight_shift_eq [NeZero k] (x : Fin k → Fin σ) (c : Fin k) :
    weight (fun p => x (p + c)) = zeta k ^ ((-c : Fin k) : ℕ) * weight x := by
  have h1 : zeta k ^ (c : ℕ) * zeta k ^ ((-c : Fin k) : ℕ) = 1 := by
    rw [← pow_add, ← zeta_pow_mod, ← Fin.val_add, add_neg_cancel, Fin.val_zero, pow_zero]
  rw [← weight_shift x c]
  linear_combination (-(weight fun p => x (p + c))) * h1

/-- **Rotating a word turns its Mykkeltveit embedding.** Let $k \ne 0$ and let `x` be a word of
length $k$ over `Fin σ`. The embedding of $x' =$ `rotateRight x` is that of `x` turned
counterclockwise by the angle $2\pi / k$: $R(x') = \cos(2\pi/k) R(x) - \sin(2\pi/k) I(x)$ and
$I(x') = \sin(2\pi/k) R(x) + \cos(2\pi/k) I(x)$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (the embedding as a weighted sum of the $k$th roots of
unity), and Figure 1. -/
theorem embedding_rotateRight [NeZero k] (x : Fin k → Fin σ) :
    embedding (rotateRight x) =
      (Real.cos (2 * Real.pi / k) * embeddingRe x - Real.sin (2 * Real.pi / k) * embeddingIm x,
        Real.sin (2 * Real.pi / k) * embeddingRe x +
          Real.cos (2 * Real.pi / k) * embeddingIm x) := by
  have h1 := zeta_pow_re (k := k) 1
  have h2 := zeta_pow_im (k := k) 1
  simp only [pow_one, Nat.cast_one, mul_one] at h1 h2
  simp only [embedding, ← weight_re, ← weight_im, weight_rotateRight, Complex.mul_re,
    Complex.mul_im, h1, h2]
  rw [Prod.mk.injEq]
  constructor <;> ring

private theorem rotateRight_apply_of_adj [NeZero k] {x y : Fin k → Fin σ} (h : DeBruijnAdj x y)
    {i : Fin k} (hi : i ≠ 0) : rotateRight y i = x i := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne k)).symm⟩
  have hval : ((i - 1 : Fin (n + 1)) : ℕ) = i - 1 := by simp [Fin.coe_sub_one, hi]
  have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
  have := h (i - 1) (by rw [hval]; omega)
  simp only [rotateRight]
  rw [this]
  congr 1
  ext
  simp only [hval]
  omega

private theorem weight_eq_add_of_agree [NeZero k] {a b : Fin k → Fin σ}
    (h : ∀ i, i ≠ 0 → a i = b i) :
    weight a = weight b + (((a 0 : ℕ) : ℂ) - ((b 0 : ℕ) : ℂ)) := by
  have : weight a - weight b = ((a 0 : ℕ) : ℂ) - ((b 0 : ℕ) : ℂ) := by
    unfold weight
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (0 : Fin k)]
    · simp
    · intro i _ hi
      rw [h i hi, sub_self]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  linear_combination this

private theorem sum_zeta_pow (hk : 2 ≤ k) : ∑ i : Fin k, zeta k ^ (i : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => zeta k ^ i)]
  exact (Complex.isPrimitiveRoot_exp k (by omega)).geom_sum_eq_zero (by omega)

private theorem sum_sin_eq_zero (k : ℕ) :
    ∑ i : Fin k, Real.sin (2 * Real.pi * (i : ℕ) / k) = 0 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> simp
  · have h := congrArg Complex.im (sum_zeta_pow hk)
    simpa [Complex.im_sum, zeta_pow_im] using h

private theorem embeddingIm_eq_zero_of_le_two (hk : k ≤ 2) (x : Fin k → Fin σ) :
    embeddingIm x = 0 := by
  unfold embeddingIm
  interval_cases k
  · simp
  · simp
  · simp [Fin.sum_univ_two]

/-- **Incoming neighbours share the imaginary part.** Let $k \ne 0$ and let `x`, `y` be words of
length $k$ over `Fin σ` with an arc from `x` to `y` (`DeBruijnAdj x y`). Then $I(y') = I(x)$ for
$y' =$ `rotateRight y`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Double decycling-set-based minimizer orders, Lemma 1. -/
theorem embeddingIm_rotateRight_of_deBruijnAdj [NeZero k] {x y : Fin k → Fin σ}
    (h : DeBruijnAdj x y) : embeddingIm (rotateRight y) = embeddingIm x := by
  unfold embeddingIm
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst hi
    simp
  · rw [rotateRight_apply_of_adj h hi]

private theorem closedWalk_apply [NeZero k] {c : ℕ → Fin k → Fin σ}
    (hadj : ∀ j, DeBruijnAdj (c j) (c (j + 1))) :
    ∀ (i : ℕ) (hi : i < k) (j : ℕ), c j ⟨i, hi⟩ = c (j + i) 0 := by
  intro i
  induction i with
  | zero =>
    intro hi j
    rfl
  | succ i ih =>
    intro hi j
    calc c j ⟨i + 1, hi⟩ = c (j + 1) ⟨i, by omega⟩ := (hadj j ⟨i, by omega⟩ hi).symm
      _ = c (j + 1 + i) 0 := ih (by omega) (j + 1)
      _ = c (j + (i + 1)) 0 := by rw [show j + 1 + i = j + (i + 1) by omega]

private theorem sum_range_add_periodic {m : ℕ} (f : ℕ → ℝ) (hf : ∀ j, f (j + m) = f j)
    (i : ℕ) : ∑ j ∈ Finset.range m, f (j + i) = ∑ j ∈ Finset.range m, f j := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Finset.sum_range_succ (fun j => f (j + i)) m
    have h2 := Finset.sum_range_succ' (fun j => f (j + i)) m
    have h3 : f (m + i) = f (0 + i) := by rw [Nat.zero_add, Nat.add_comm, hf]
    rw [← ih]
    simp only [show ∀ j, j + (i + 1) = j + 1 + i from fun j => by omega]
    linarith

private theorem sum_embeddingIm_eq_zero_of_isClosedWalk [NeZero k] {m : ℕ} {c : ℕ → Fin k → Fin σ}
    (hc : IsClosedWalk m c) : ∑ j ∈ Finset.range m, embeddingIm (c j) = 0 := by
  obtain ⟨-, hadj, hper⟩ := hc
  have key : ∀ j, embeddingIm (c j) =
      ∑ i : Fin k, ((c (j + i) 0 : ℕ) : ℝ) * Real.sin (2 * Real.pi * (i : ℕ) / k) := by
    intro j
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show c j i = c j ⟨i, i.isLt⟩ from rfl, closedWalk_apply hadj]
  simp only [key]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hs : ∀ i : ℕ, ∑ j ∈ Finset.range m, ((c (j + i) 0 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range m, ((c j 0 : ℕ) : ℝ) :=
    sum_range_add_periodic (fun j => ((c j 0 : ℕ) : ℝ)) (fun j => by simp only [hper])
  simp only [hs, ← Finset.mul_sum, sum_sin_eq_zero, mul_zero]

private theorem shift_mem_orbit [NeZero k] (x : Fin k → Fin σ) (c : Fin k) :
    (fun p => x (p + c)) ∈ tupleRotationOrbit x :=
  mem_orbit_iff.2 ⟨c, rfl⟩

private theorem orbit_eq_of_mem [NeZero k] {x y : Fin k → Fin σ}
    (h : y ∈ tupleRotationOrbit x) : tupleRotationOrbit y = tupleRotationOrbit x := by
  obtain ⟨c, rfl⟩ := mem_orbit_iff.1 h
  ext z
  simp only [mem_orbit_iff]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d + c, funext fun p => by simp only [add_assoc]⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e - c, funext fun p => by simp only [add_assoc, sub_add_cancel]⟩

private theorem rotateRight_mem_orbit [NeZero k] (x : Fin k → Fin σ) :
    rotateRight x ∈ tupleRotationOrbit x :=
  mem_orbit_iff.2 ⟨-1, funext fun p => by simp [rotateRight, sub_eq_add_neg]⟩

private theorem toLex_lt_of_apply {a b : Fin k → Fin σ} (i : Fin k) (h1 : ∀ j < i, a j = b j)
    (h2 : a i < b i) : toLex a < toLex b :=
  ⟨i, h1, h2⟩

private theorem zeta_im_pos (hk : 3 ≤ k) : 0 < (zeta k).im := by
  have h := zeta_pow_im (k := k) 1
  simp only [pow_one, Nat.cast_one, mul_one] at h
  rw [h]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private theorem eq_zero_of_im_eq_zero (hk : 3 ≤ k) {z : ℂ} (h1 : z.im = 0)
    (h2 : (zeta k * z).im = 0) : z = 0 := by
  rw [Complex.mul_im, h1, mul_zero, zero_add] at h2
  have hre : z.re = 0 := (mul_eq_zero.1 h2).resolve_left (zeta_im_pos hk).ne'
  exact Complex.ext hre h1

/-- **Two consecutive zero rotations force a zero class.** Let $k \ne 0$ and let `x` be a word of
length $k$ over `Fin σ` with $I(x) = 0$ and $I(x') = 0$ for $x' =$ `rotateRight x`. Then $I(y) = 0$
for every rotation `y ∈ tupleRotationOrbit x`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, proof of Proposition 1, after Lemma 1 of J. Mykkeltveit, *A proof of Golomb's conjecture
for the de Bruijn graph*, Journal of Combinatorial Theory, Series B 13 (1972), 40–45. -/
theorem forall_embeddingIm_eq_zero_of_rotateRight [NeZero k] {x : Fin k → Fin σ}
    (h1 : embeddingIm x = 0) (h2 : embeddingIm (rotateRight x) = 0) :
    ∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0 := by
  intro y hy
  rcases Nat.lt_or_ge k 3 with hk | hk
  · exact embeddingIm_eq_zero_of_le_two (by omega) y
  have hw : weight x = 0 := by
    refine eq_zero_of_im_eq_zero hk (by rw [weight_im, h1]) ?_
    rw [← weight_rotateRight, weight_im, h2]
  obtain ⟨c, rfl⟩ := mem_orbit_iff.1 hy
  rw [← weight_im, weight_shift_eq, hw, mul_zero, Complex.zero_im]

private theorem ofNat_zero' [NeZero k] : Fin.ofNat k 0 = 0 := by
  ext
  simp

private theorem ofNat_succ' [NeZero k] (j : ℕ) : Fin.ofNat k (j + 1) = Fin.ofNat k j + 1 := by
  ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', ← Nat.add_mod]

private theorem ofNat_val' [NeZero k] (e : Fin k) : Fin.ofNat k e = e := by
  ext
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt e.isLt]

private theorem shift_val_eq [NeZero k] (x : Fin k → Fin σ) (t : ℕ) (p : Fin k) :
    x (p + Fin.ofNat k t) = x (Fin.ofNat k ((p : ℕ) + t)) := by
  congr 1
  ext
  rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod]

/-- **Mykkeltveit's set is decycling.** For $k \ne 0$ and every alphabet size `σ`, the set
`mykkeltveitSet σ k` meets every closed walk of the complete de Bruijn graph on the words of length
$k$ over `Fin σ`.

Source: J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of
Combinatorial Theory, Series B 13 (1972), 40–45; D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R.
Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling
sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling sets. -/
theorem mykkeltveitSet_isDecyclingSet [NeZero k] : IsDecyclingSet (mykkeltveitSet σ k) := by
  intro m c hc
  have hsum := sum_embeddingIm_eq_zero_of_isClosedWalk hc
  obtain ⟨hm, hadj, hper⟩ := hc
  by_contra hno
  push Not at hno
  have hper' : ∀ q r, c (r + m * q) = c r := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hnot : ∀ j, c j ∉ mykkeltveitSet σ k := by
    intro j
    rw [← Nat.mod_add_div j m, hper']
    exact hno _ (Nat.mod_lt _ hm)
  have hback : ∀ j, 0 < embeddingIm (c (j + 1)) → 0 < embeddingIm (c j) := by
    intro j hj
    have h1 : ¬ embeddingIm (rotateRight (c (j + 1))) ≤ 0 := fun h =>
      hnot (j + 1) (Or.inl ⟨hj, h⟩)
    rw [embeddingIm_rotateRight_of_deBruijnAdj (hadj j)] at h1
    exact lt_of_not_ge h1
  have hall : ∀ t, 0 < embeddingIm (c t) → ∀ d j, j + d = t → 0 < embeddingIm (c j) := by
    intro t ht d
    induction d with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      rw [hj]
      exact ht
    | succ d ih =>
      intro j hj
      exact hback j (ih (j + 1) (by omega))
  have hnonpos : ∀ j, embeddingIm (c j) ≤ 0 := by
    intro t
    by_contra ht
    push Not at ht
    have hpos : ∀ j, 0 < embeddingIm (c j) := by
      intro j
      have hle : j ≤ t + m * j := le_add_left (Nat.le_mul_of_pos_left j hm)
      refine hall (t + m * j) ?_ (t + m * j - j) j (by omega)
      rw [hper']
      exact ht
    have : 0 < ∑ j ∈ Finset.range m, embeddingIm (c j) :=
      Finset.sum_pos (fun j _ => hpos j) (Finset.nonempty_range_iff.2 (by omega))
    linarith
  have hzero : ∀ j, embeddingIm (c j) = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hnonpos j).1 hsum
    intro j
    rw [← Nat.mod_add_div j m, hper']
    exact h _ (Finset.mem_range.2 (Nat.mod_lt _ hm))
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by have := NeZero.ne k; omega) with hk | hk | hk
  · subst hk
    refine hnot 0 (Or.inr ⟨fun y _ => embeddingIm_eq_zero_of_le_two (by omega) y, ?_⟩)
    intro y hy
    obtain ⟨e, rfl⟩ := mem_orbit_iff.1 hy
    have : (fun p => c 0 (p + e)) = c 0 := funext fun p => by
      rw [Subsingleton.elim (p + e) p]
    rw [this]
  · subst hk
    have hdesc : ∀ j, (c (j + 1) 0 : ℕ) < (c j 0 : ℕ) := by
      intro j
      have hnl : ¬ ∀ y ∈ tupleRotationOrbit (c j), toLex (c j) ≤ toLex y := fun h =>
        hnot j (Or.inr ⟨fun y _ => embeddingIm_eq_zero_of_le_two le_rfl y, h⟩)
      push Not at hnl
      obtain ⟨y, hy, hlt⟩ := hnl
      obtain ⟨e, rfl⟩ := mem_orbit_iff.1 hy
      have hadj0 : c (j + 1) 0 = c j 1 := hadj j 0 (by norm_num)
      rw [hadj0, ← Fin.lt_def]
      rcases (show e = 0 ∨ e = 1 by fin_cases e <;> simp) with rfl | rfl
      · exact absurd hlt (by simp)
      · by_contra hge
        push Not at hge
        rcases hge.lt_or_eq with h | h
        · refine absurd hlt (not_lt.2 (toLex_lt_of_apply 0 ?_ ?_).le)
          · intro i hi
            exact absurd hi (Fin.not_lt_zero i)
          · simpa using h
        · have he : (fun p : Fin 2 => c j (p + 1)) = c j := by
            funext p
            fin_cases p
            · simp [h]
            · simp [h, show (1 + 1 : Fin 2) = 0 from rfl]
          rw [he] at hlt
          exact lt_irrefl _ hlt
    have hchain : ∀ n, (c n 0 : ℕ) + n ≤ (c 0 0 : ℕ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hdesc n; omega
    have h := hchain m
    rw [show c m = c 0 by simpa using hper 0] at h
    omega
  · have hw1 : ∀ j, weight (c (j + 1)) = 0 := by
      intro j
      refine eq_zero_of_im_eq_zero hk (by rw [weight_im]; exact hzero (j + 1)) ?_
      rw [← weight_rotateRight, weight_im, embeddingIm_rotateRight_of_deBruijnAdj (hadj j)]
      exact hzero j
    have hw : ∀ j, weight (c j) = 0 := by
      intro j
      cases j with
      | zero =>
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [← hper 0, Nat.zero_add]
        exact hw1 m'
      | succ j => exact hw1 j
    have hR : ∀ j, rotateRight (c (j + 1)) = c j := by
      intro j
      funext i
      by_cases hi : i = 0
      · subst hi
        have h := weight_eq_add_of_agree (a := rotateRight (c (j + 1))) (b := c j)
          fun i hi => rotateRight_apply_of_adj (hadj j) hi
        rw [weight_rotateRight, hw, hw, mul_zero, zero_add] at h
        have h' : ((rotateRight (c (j + 1)) 0 : ℕ) : ℂ) = ((c j 0 : ℕ) : ℂ) := by
          linear_combination -h
        exact Fin.ext (by exact_mod_cast h')
      · exact rotateRight_apply_of_adj (hadj j) hi
    have hshift : ∀ j, c j = fun p => c 0 (p + Fin.ofNat k j) := by
      intro j
      induction j with
      | zero =>
        funext p
        rw [ofNat_zero', add_zero]
      | succ j ih =>
        funext p
        have h1 : c (j + 1) p = rotateRight (c (j + 1)) (p + 1) := by simp [rotateRight]
        rw [h1, hR j, ih, ofNat_succ']
        simp only [add_assoc, add_comm (1 : Fin k)]
    obtain ⟨e₀, -, he₀⟩ := Finset.exists_min_image Finset.univ
      (fun e : Fin k => toLex (fun p => c 0 (p + e))) Finset.univ_nonempty
    have hce : c (e₀ : ℕ) = fun p => c 0 (p + e₀) := by
      rw [hshift, ofNat_val']
    apply hnot (e₀ : ℕ)
    rw [hce]
    refine Or.inr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [orbit_eq_of_mem (shift_mem_orbit _ _)] at hy
      obtain ⟨e, rfl⟩ := mem_orbit_iff.1 hy
      have := hzero (e : ℕ)
      rwa [hshift, ofNat_val'] at this
    · rw [orbit_eq_of_mem (shift_mem_orbit _ _)] at hy
      obtain ⟨e, rfl⟩ := mem_orbit_iff.1 hy
      exact he₀ e (Finset.mem_univ e)

private theorem im_zeta_pow_mul (w : ℂ) (n : ℕ) :
    (zeta k ^ n * w).im = ‖w‖ * Real.sin (Complex.arg w + 2 * Real.pi * n / k) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, zeta_pow]
  rw [show Complex.exp (((2 * Real.pi * n / k : ℝ) : ℂ) * Complex.I) *
      ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) =
      (‖w‖ : ℂ) * Complex.exp (((Complex.arg w + 2 * Real.pi * n / k : ℝ) : ℂ) * Complex.I) by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring]
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem sin_exit {φ δ : ℝ} (h1 : 0 < Real.sin φ) (h2 : Real.sin (φ + δ) ≤ 0)
    (hδ : 0 < δ) :
    ∃ n : ℤ, Real.pi - δ ≤ φ - n * (2 * Real.pi) ∧ φ - n * (2 * Real.pi) < Real.pi := by
  have h2π : 0 < 2 * Real.pi := by positivity
  set n := ⌊φ / (2 * Real.pi)⌋
  have hfl1 : (n : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
  have hfl2 : φ / (2 * Real.pi) < n + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2π] at hfl1
  rw [div_lt_iff₀ h2π] at hfl2
  have hs1 : Real.sin (φ - n * (2 * Real.pi)) = Real.sin φ := Real.sin_sub_int_mul_two_pi φ n
  have hs2 : Real.sin (φ - n * (2 * Real.pi) + δ) = Real.sin (φ + δ) := by
    rw [show φ - n * (2 * Real.pi) + δ = (φ + δ) - n * (2 * Real.pi) by ring]
    exact Real.sin_sub_int_mul_two_pi _ n
  have hψ0 : 0 ≤ φ - n * (2 * Real.pi) := by linarith
  have hψ1 : φ - n * (2 * Real.pi) < 2 * Real.pi := by linarith
  have hlt : φ - n * (2 * Real.pi) < Real.pi := by
    by_contra h
    push Not at h
    have : Real.sin (φ - n * (2 * Real.pi)) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> linarith
    linarith
  refine ⟨n, ?_, hlt⟩
  by_contra h
  push Not at h
  have : 0 < Real.sin (φ - n * (2 * Real.pi) + δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

private theorem exit_unique (hk : 3 ≤ k) {w : ℂ} (hw : w ≠ 0) {a b : ℕ} (ha : a < k)
    (hb : b < k) (ha1 : 0 < (zeta k ^ a * w).im) (ha2 : (zeta k ^ (a + 1) * w).im ≤ 0)
    (hb1 : 0 < (zeta k ^ b * w).im) (hb2 : (zeta k ^ (b + 1) * w).im ≤ 0) : a = b := by
  have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hδ : 0 < 2 * Real.pi / k := by positivity
  have key : ∀ n : ℕ, 0 < (zeta k ^ n * w).im → (zeta k ^ (n + 1) * w).im ≤ 0 →
      ∃ q : ℤ, Real.pi - 2 * Real.pi / k ≤
          Complex.arg w + 2 * Real.pi * n / k - q * (2 * Real.pi) ∧
        Complex.arg w + 2 * Real.pi * n / k - q * (2 * Real.pi) < Real.pi := by
    intro n h1 h2
    rw [im_zeta_pow_mul] at h1 h2
    apply sin_exit _ _ hδ
    · by_contra hs
      push Not at hs
      nlinarith
    · have he : Complex.arg w + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / k =
          Complex.arg w + 2 * Real.pi * n / k + 2 * Real.pi / k := by
        push_cast
        ring
      rw [he] at h2
      by_contra hs
      push Not at hs
      nlinarith
  obtain ⟨qa, ha3, ha4⟩ := key a ha1 ha2
  obtain ⟨qb, hb3, hb4⟩ := key b hb1 hb2
  have hX : (2 * Real.pi / k) * (((a : ℝ) - b) - ((qa : ℝ) - qb) * k) =
      (Complex.arg w + 2 * Real.pi * a / k - qa * (2 * Real.pi)) -
        (Complex.arg w + 2 * Real.pi * b / k - qb * (2 * Real.pi)) := by
    field_simp
    ring
  have hX1 : ((a : ℝ) - b) - ((qa : ℝ) - qb) * k < 1 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hδ.le
    linarith
  have hX2 : -1 < ((a : ℝ) - b) - ((qa : ℝ) - qb) * k := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hδ.le
    linarith
  have hz1 : ((a : ℤ) - b - (qa - qb) * k : ℤ) < 1 := by exact_mod_cast hX1
  have hz2 : (-1 : ℤ) < ((a : ℤ) - b - (qa - qb) * k : ℤ) := by exact_mod_cast hX2
  have hz : (a : ℤ) - b = (qa - qb) * k := by omega
  rcases lt_trichotomy (qa - qb) 0 with hd | hd | hd
  · have : (qa - qb) * (k : ℤ) ≤ -k := by nlinarith
    omega
  · rw [hd, zero_mul] at hz
    omega
  · have : (k : ℤ) ≤ (qa - qb) * k := by nlinarith
    omega

private theorem exists_exit (P : ℕ → Prop) (hk : 0 < k)
    (hper : ∀ n, P (n + k) ↔ P n) (h1 : ∃ n, P n) (h2 : ∃ n, ¬ P n) :
    ∃ n < k, P n ∧ ¬ P (n + 1) := by
  classical
  have hper' : ∀ q n, P (n + k * q) ↔ P n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro n
      rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hmod : ∀ n, P (n % k) ↔ P n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n k, hper']
  obtain ⟨n₀, hn₀⟩ := h1
  obtain ⟨n₁, hn₁⟩ := h2
  have hex : ∃ t, ¬ P (n₀ + t) :=
    ⟨n₁ + k * n₀ - n₀, by
      rw [show n₀ + (n₁ + k * n₀ - n₀) = n₁ + k * n₀ by
        have : n₀ ≤ k * n₀ := Nat.le_mul_of_pos_left n₀ hk
        omega, hper']
      exact hn₁⟩
  have ht0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, Nat.add_zero] at this
    exact this hn₀
  have hprev : P (n₀ + (Nat.find hex - 1)) := by
    by_contra h
    exact Nat.find_min hex (by omega) h
  refine ⟨(n₀ + (Nat.find hex - 1)) % k, Nat.mod_lt _ hk, (hmod _).2 hprev, ?_⟩
  have hspec := Nat.find_spec hex
  have heq : (n₀ + (Nat.find hex - 1)) % k + 1 + k * ((n₀ + (Nat.find hex - 1)) / k) =
      n₀ + Nat.find hex := by
    have := Nat.mod_add_div (n₀ + (Nat.find hex - 1)) k
    omega
  rw [← hper' ((n₀ + (Nat.find hex - 1)) / k), heq]
  exact hspec

private theorem sum_im_zeta_pow_mul (hk : 2 ≤ k) (w : ℂ) :
    ∑ n ∈ Finset.range k, (zeta k ^ n * w).im = 0 := by
  rw [← Complex.im_sum, ← Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun i => zeta k ^ i), sum_zeta_pow hk, zero_mul,
    Complex.zero_im]

private theorem exists_pos_and_neg (hk : 2 ≤ k) {w : ℂ} {n₀ : ℕ}
    (h0 : (zeta k ^ n₀ * w).im ≠ 0) [NeZero k] :
    (∃ n, 0 < (zeta k ^ n * w).im) ∧ ∃ n, (zeta k ^ n * w).im < 0 := by
  have hmod : (zeta k ^ (n₀ % k) * w).im ≠ 0 := by rwa [zeta_pow_mod]
  have hmem : n₀ % k ∈ Finset.range k := Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  have hs := sum_im_zeta_pow_mul hk w
  constructor
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonpos fun n _ => h n).1 hs _ hmem
    exact hmod this
  · by_contra h
    push Not at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun n _ => h n).1 hs _ hmem
    exact hmod this

private theorem weight_elt [NeZero k] (x : Fin k → Fin σ) (n : ℕ) :
    weight (fun p => x (p + -Fin.ofNat k n)) = zeta k ^ n * weight x := by
  rw [weight_shift_eq, neg_neg, Fin.val_ofNat, zeta_pow_mod]

private theorem elt_rotateRight [NeZero k] (x : Fin k → Fin σ) (n : ℕ) :
    rotateRight (fun p => x (p + -Fin.ofNat k n)) = fun p => x (p + -Fin.ofNat k (n + 1)) := by
  funext p
  simp only [rotateRight, ofNat_succ']
  congr 1
  abel

/-- **Mykkeltveit's rotation lemma.** Let $k \ne 0$ and let `x` be a word of length $k$ over `Fin σ`
with a rotation `y₀ ∈ tupleRotationOrbit x` such that $I(y_0) \ne 0$. Write $y'$ for
`rotateRight y`. Then:

1. exactly one rotation `y` of `x` has $I(y) > 0$ and $I(y') \le 0$;
2. exactly one rotation `y` of `x` has $I(y) < 0$ and $I(y') \ge 0$;
3. no rotation `y` of `x` has $I(y) = 0$ and $I(y') = 0$.

Source: Lemma 1 of J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal
of Combinatorial Theory, Series B 13 (1972), 40–45, as stated in D. Pellow, L. Pu, B. Ekim, L.
Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k
using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling
sets. -/
theorem mykkeltveit_rotation_lemma [NeZero k] {x : Fin k → Fin σ}
    (hx : ∃ y ∈ tupleRotationOrbit x, embeddingIm y ≠ 0) :
    (∃! y, y ∈ tupleRotationOrbit x ∧ 0 < embeddingIm y ∧ embeddingIm (rotateRight y) ≤ 0) ∧
    (∃! y, y ∈ tupleRotationOrbit x ∧ embeddingIm y < 0 ∧ 0 ≤ embeddingIm (rotateRight y)) ∧
    ∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0 → embeddingIm (rotateRight y) ≠ 0 := by
  obtain ⟨y₀, hy₀, hI₀⟩ := hx
  have hk : 3 ≤ k := by
    by_contra h
    exact hI₀ (embeddingIm_eq_zero_of_le_two (by omega) y₀)
  have hkpos : 0 < k := by omega
  set w := weight x with hw_def
  -- every orbit element is `elt n` for some `n < k`
  have hrep : ∀ y ∈ tupleRotationOrbit x, ∃ n < k, y = fun p => x (p + -Fin.ofNat k n) := by
    intro y hy
    obtain ⟨c, rfl⟩ := mem_orbit_iff.1 hy
    refine ⟨((-c : Fin k) : ℕ), (-c).isLt, ?_⟩
    rw [ofNat_val', neg_neg]
  have hI : ∀ n : ℕ, embeddingIm (fun p => x (p + -Fin.ofNat k n)) = (zeta k ^ n * w).im := by
    intro n
    rw [← weight_im, weight_elt]
  have hIR : ∀ n : ℕ, embeddingIm (rotateRight fun p => x (p + -Fin.ofNat k n)) =
      (zeta k ^ (n + 1) * w).im := by
    intro n
    rw [elt_rotateRight, hI]
  have hmem : ∀ n : ℕ, (fun p => x (p + -Fin.ofNat k n)) ∈ tupleRotationOrbit x :=
    fun n => shift_mem_orbit x _
  obtain ⟨n₀, -, rfl⟩ := hrep y₀ hy₀
  rw [hI] at hI₀
  have hw : w ≠ 0 := by
    intro h
    rw [h, mul_zero, Complex.zero_im] at hI₀
    exact hI₀ rfl
  obtain ⟨hpos, hneg⟩ := exists_pos_and_neg (by omega) hI₀
  have hperf : ∀ n, (zeta k ^ (n + k) * w).im = (zeta k ^ n * w).im := fun n => by
    rw [pow_add, zeta_pow_self, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, hn, h1, h2⟩ := exists_exit (fun n => 0 < (zeta k ^ n * w).im) hkpos
      (fun n => by simp only [hperf]) hpos ⟨_, not_lt.2 hneg.choose_spec.le⟩
    refine ⟨_, ⟨hmem n, by rwa [hI], by rw [hIR]; exact le_of_not_gt h2⟩, ?_⟩
    rintro y ⟨hy, hy1, hy2⟩
    obtain ⟨n', hn', rfl⟩ := hrep y hy
    rw [hI] at hy1
    rw [hIR] at hy2
    rw [exit_unique hk hw hn' hn hy1 hy2 h1 (le_of_not_gt h2)]
  · have hw' : -w ≠ 0 := neg_ne_zero.2 hw
    have hnegim : ∀ n, (zeta k ^ n * -w).im = -(zeta k ^ n * w).im := fun n => by
      rw [mul_neg, Complex.neg_im]
    obtain ⟨n, hn, h1, h2⟩ := exists_exit (fun n => (zeta k ^ n * w).im < 0) hkpos
      (fun n => by simp only [hperf]) hneg ⟨_, not_lt.2 hpos.choose_spec.le⟩
    refine ⟨_, ⟨hmem n, by rwa [hI], by rw [hIR]; exact le_of_not_gt h2⟩, ?_⟩
    rintro y ⟨hy, hy1, hy2⟩
    obtain ⟨n', hn', rfl⟩ := hrep y hy
    rw [hI] at hy1
    rw [hIR] at hy2
    have h2' := le_of_not_gt h2
    have heq : n' = n := by
      refine exit_unique hk hw' hn' hn ?_ ?_ ?_ ?_ <;> rw [hnegim] <;> linarith
    rw [heq]
  · intro y hy h0 h1
    obtain ⟨n, -, rfl⟩ := hrep y hy
    rw [hI] at h0
    rw [hIR, pow_succ', mul_assoc] at h1
    have := eq_zero_of_im_eq_zero hk h0 h1
    exact hw ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _)))

/-- **Pure cycles are closed walks.** Let $k \ne 0$ and let `x` be a word of length $k$ over
`Fin σ`. The rotations `j ↦ fun p => x (p + Fin.ofNat k j)` of `x` form a closed walk of length $k$
in the complete de Bruijn graph.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (pure cycles). -/
theorem isClosedWalk_rotations [NeZero k] (x : Fin k → Fin σ) :
    IsClosedWalk k fun j => fun p => x (p + Fin.ofNat k j) := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne k), fun j i hi => ?_, fun j => ?_⟩
  · have hk : 2 ≤ k := by omega
    change x (i + Fin.ofNat k (j + 1)) = x (⟨i + 1, hi⟩ + Fin.ofNat k j)
    refine congrArg x (Fin.ext ?_)
    rw [Fin.val_add, Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod, Nat.add_mod_mod,
      show (i : ℕ) + (j + 1) = i + 1 + j by omega]
  · funext p
    change x (p + Fin.ofNat k (j + k)) = x (p + Fin.ofNat k j)
    rw [show Fin.ofNat k (j + k) = Fin.ofNat k j from
      Fin.ext (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_right])]

/-- **Every decycling set meets every pure cycle.** Let $k \ne 0$ and let `D` be a decycling set
(`IsDecyclingSet D`) of the complete de Bruijn graph on the words of length $k$ over `Fin σ`. Then
every word `x` has a rotation `y ∈ tupleRotationOrbit x` with `y ∈ D`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets (pure cycles). -/
theorem IsDecyclingSet.exists_mem_orbit [NeZero k] {D : Set (Fin k → Fin σ)}
    (hD : IsDecyclingSet D) (x : Fin k → Fin σ) : ∃ y ∈ tupleRotationOrbit x, y ∈ D := by
  obtain ⟨j, -, hj⟩ := hD k _ (isClosedWalk_rotations x)
  exact ⟨_, shift_mem_orbit x _, hj⟩

/-- **Mykkeltveit's set has exactly one node per pure cycle.** For $k \ne 0$ and every word `x` of
length $k$ over `Fin σ`, exactly one rotation `y ∈ tupleRotationOrbit x` lies in
`mykkeltveitSet σ k`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Minimum decycling sets, after J. Mykkeltveit, *A proof of Golomb's conjecture
for the de Bruijn graph*, Journal of Combinatorial Theory, Series B 13 (1972), 40–45. -/
theorem existsUnique_mem_orbit_mykkeltveitSet [NeZero k] (x : Fin k → Fin σ) :
    ∃! y, y ∈ tupleRotationOrbit x ∧ y ∈ mykkeltveitSet σ k := by
  by_cases hz : ∀ y ∈ tupleRotationOrbit x, embeddingIm y = 0
  · obtain ⟨e₀, -, he₀⟩ := Finset.exists_min_image Finset.univ
      (fun e : Fin k => toLex (fun p => x (p + e))) Finset.univ_nonempty
    have hmin : ∀ y ∈ tupleRotationOrbit x, toLex (fun p => x (p + e₀)) ≤ toLex y := by
      intro y hy
      obtain ⟨e, rfl⟩ := mem_orbit_iff.1 hy
      exact he₀ e (Finset.mem_univ e)
    have ho := orbit_eq_of_mem (shift_mem_orbit x e₀)
    refine ⟨_, ⟨shift_mem_orbit x e₀, Or.inr ⟨?_, ?_⟩⟩, ?_⟩
    · rw [ho]
      exact hz
    · rw [ho]
      exact hmin
    · rintro y ⟨hy, hyD⟩
      rcases hyD with ⟨hpos, -⟩ | ⟨-, hlex⟩
      · exact absurd (hz y hy) hpos.ne'
      · rw [orbit_eq_of_mem hy] at hlex
        exact toLex.injective (le_antisymm (hlex _ (shift_mem_orbit x e₀)) (hmin y hy))
  · push Not at hz
    obtain ⟨⟨y, ⟨hy, hpos⟩, huniq⟩, -, -⟩ := mykkeltveit_rotation_lemma hz
    refine ⟨y, ⟨hy, Or.inl hpos⟩, ?_⟩
    rintro z ⟨hz1, hz2⟩
    rcases hz2 with h | ⟨h, -⟩
    · exact huniq z ⟨hz1, h⟩
    · obtain ⟨y', hy', hI⟩ := hz
      rw [orbit_eq_of_mem hz1] at h
      exact absurd (h y' hy') hI

/-- **Mykkeltveit's set is a minimum decycling set.** For $k \ne 0$ and every alphabet size `σ`,
`mykkeltveitSet σ k` is a decycling set of the complete de Bruijn graph on the words of length $k$
over `Fin σ`, and `(mykkeltveitSet σ k).ncard ≤ D.ncard` for every decycling set `D` of that graph.

Source: J. Mykkeltveit, *A proof of Golomb's conjecture for the de Bruijn graph*, Journal of
Combinatorial Theory, Series B 13 (1972), 40–45; D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R.
Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling
sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling sets. -/
theorem mykkeltveitSet_isMinimumDecyclingSet [NeZero k] :
    IsMinimumDecyclingSet (mykkeltveitSet σ k) := by
  refine ⟨mykkeltveitSet_isDecyclingSet, fun D' hD' => ?_⟩
  choose f hf using fun y => hD'.exists_mem_orbit y
  refine Set.ncard_le_ncard_of_injOn f (fun y _ => (hf y).2) ?_ (Set.toFinite D')
  intro y₁ hy₁ y₂ hy₂ heq
  have ho : tupleRotationOrbit y₁ = tupleRotationOrbit y₂ := by
    rw [← orbit_eq_of_mem (hf y₁).1, heq, orbit_eq_of_mem (hf y₂).1]
  have hy₂mem : y₂ ∈ tupleRotationOrbit y₁ := by
    rw [ho]
    exact self_mem_tupleRotationOrbit y₂
  exact (existsUnique_mem_orbit_mykkeltveitSet y₁).unique
    ⟨self_mem_tupleRotationOrbit y₁, hy₁⟩ ⟨hy₂mem, hy₂⟩

/-- **One iteration of the least-rotation scan.** Let $k \ne 0$, let `x` be a word of length $k$
over `Fin σ`, and write $x_n$ for the letter `x (Fin.ofNat k n)`, the index $n$ taken modulo $k$.
For a position `j` and a counter `i`, the step returns `Sum.inl false` when $x_j < x_i$. Otherwise
let $i' = 0$ when $x_i < x_j$ and $i' = i + 1$ when not; the step returns `Sum.inl true` when
$k - 1 \le j$ and $i' \bmod k = 0$, and `Sum.inr i'` in the remaining case.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 11–14. -/
def scanStep [NeZero k] (x : Fin k → Fin σ) (j i : ℕ) : Bool ⊕ ℕ :=
  if x (Fin.ofNat k j) < x (Fin.ofNat k i) then Sum.inl false
  else if k - 1 ≤ j ∧
      (if x (Fin.ofNat k i) < x (Fin.ofNat k j) then 0 else i + 1) % k = 0 then
    Sum.inl true
  else Sum.inr (if x (Fin.ofNat k i) < x (Fin.ofNat k j) then 0 else i + 1)

/-- **Least-rotation scan loop.** For $k \ne 0$ and a word `x` of length $k$ over `Fin σ`,
`scanLoop x f j i` runs at most `f` iterations of `scanStep x`, starting at position `j` with
counter `i`; after an iteration that returns `Sum.inr i'` it goes on at position `j + 1` with
counter `i'`. It returns the pair of the answer, which is the `Bool` of the first `Sum.inl` or
`false` once the `f` iterations are used up, and the number of iterations executed.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 10–15. -/
def scanLoop [NeZero k] (x : Fin k → Fin σ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _ => (false, 0)
  | f + 1, j, i =>
    match scanStep x j i with
    | Sum.inl b => (b, 1)
    | Sum.inr i' => ((scanLoop x f (j + 1) i').1, (scanLoop x f (j + 1) i').2 + 1)

/-- **Least-rotation scan of Algorithm 1.** For $k \ne 0$ and a word `x` of length $k$ over `Fin σ`,
`lexScan x` is `scanLoop x (2 * k - 1) 1 0`: the loop over positions $j = 1, \dots, 2k - 1$ of lines
10–14, started with counter $i = 0$ (line 9), whose answer is `false` when the loop ends (line 15).
The first component is the answer, the second the number of iterations executed, and the state of
the loop is the pair $(j, i)$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1, lines 9–15. -/
def lexScan [NeZero k] (x : Fin k → Fin σ) : Bool × ℕ :=
  scanLoop x (2 * k - 1) 1 0

/-- **Membership test of Algorithm 1.** For $k \ne 0$, a word `x` of length $k$ over `Fin σ` and
$x' =$ `rotateRight x`, `mdsMembership x` is `true` exactly when $I(x') \le 0$ in the case
$I(x) > 0$ (lines 5–6), is `(lexScan x).1` in the case $I(x) = 0$ and $I(x') = 0$ (lines 7–14), and
is `false` in every other case (line 15).

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Algorithm 1. -/
noncomputable def mdsMembership [NeZero k] (x : Fin k → Fin σ) : Bool :=
  if 0 < embeddingIm x then decide (embeddingIm (rotateRight x) ≤ 0)
  else if embeddingIm x = 0 ∧ embeddingIm (rotateRight x) = 0 then (lexScan x).1
  else false

/-- **Operation count of Algorithm 1.** For $k \ne 0$, a word `x` of length $k$ over `Fin σ` and
$x' =$ `rotateRight x`, `mdsMembershipCost x` is $4k$, one unit for each of the $k$ sine values of
line 1, the $k$ letters of $x'$ in line 3 and the $k$ terms of each of the sums in lines 2 and 4,
plus the number `(lexScan x).2` of loop iterations in the case $I(x) = 0$ and $I(x') = 0$.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Proposition 1 and its proof. -/
noncomputable def mdsMembershipCost [NeZero k] (x : Fin k → Fin σ) : ℕ :=
  4 * k + if embeddingIm x = 0 ∧ embeddingIm (rotateRight x) = 0 then (lexScan x).2 else 0

private abbrev ScanInv [NeZero k] (x : Fin k → Fin σ) (j i : ℕ) : Prop :=
  1 ≤ j ∧ i < j ∧ i < k ∧ (j < k ∨ j + 1 ≤ i + k ∨ j = 1) ∧
  (∀ t, j - i ≤ t → t < j → x (Fin.ofNat k t) = x (Fin.ofNat k (t - (j - i)))) ∧
  (∀ t, 1 ≤ t → t < j - i → ∃ c, t + c < j ∧
    (∀ e < c, x (Fin.ofNat k (t + e)) = x (Fin.ofNat k e)) ∧
    x (Fin.ofNat k c) < x (Fin.ofNat k (t + c)))

private abbrev LexMinNat [NeZero k] (x : Fin k → Fin σ) : Prop :=
  ∀ t : ℕ, toLex x ≤ toLex (fun p => x (p + Fin.ofNat k t))

private theorem lex_le_of_witness [NeZero k] (x : Fin k → Fin σ) (t c : ℕ)
    (hm : ∀ e < c, x (Fin.ofNat k (t + e)) = x (Fin.ofNat k e))
    (hs : c < k → x (Fin.ofNat k c) < x (Fin.ofNat k (t + c))) :
    toLex x ≤ toLex (fun p => x (p + Fin.ofNat k t)) := by
  by_cases hc : c < k
  · have e1 : Fin.ofNat k c = ⟨c, hc⟩ := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hc])
    refine le_of_lt (toLex_lt_of_apply ⟨c, hc⟩ (fun p hp => ?_) ?_)
    · rw [shift_val_eq x, Nat.add_comm, hm _ (Fin.lt_def.1 hp), ofNat_val']
    · have := hs hc
      rw [e1] at this
      change x ⟨c, hc⟩ < x (⟨c, hc⟩ + Fin.ofNat k t)
      rw [shift_val_eq x, Nat.add_comm]
      exact this
  · refine le_of_eq (congrArg toLex (funext fun p => ?_))
    rw [shift_val_eq x, Nat.add_comm, hm _ (by have := p.isLt; omega), ofNat_val']

private theorem lt_rot_of_smaller [NeZero k] (x : Fin k → Fin σ) (r i : ℕ) (hi : i < k)
    (hm : ∀ e < i, x (Fin.ofNat k (r + e)) = x (Fin.ofNat k e))
    (hs : x (Fin.ofNat k (r + i)) < x (Fin.ofNat k i)) :
    toLex (fun p => x (p + Fin.ofNat k r)) < toLex x := by
  have e1 : Fin.ofNat k i = ⟨i, hi⟩ := Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hi])
  refine toLex_lt_of_apply ⟨i, hi⟩ (fun p hp => ?_) ?_
  · rw [shift_val_eq x, Nat.add_comm, hm _ (Fin.lt_def.1 hp), ofNat_val']
  · have := hs
    rw [e1] at this
    change x (⟨i, hi⟩ + Fin.ofNat k r) < x ⟨i, hi⟩
    rw [shift_val_eq x, Nat.add_comm]
    exact this

private theorem greater_B [NeZero k] {x : Fin k → Fin σ} {j i : ℕ} (hij : i < j)
    (hA : ∀ t, j - i ≤ t → t < j → x (Fin.ofNat k t) = x (Fin.ofNat k (t - (j - i))))
    (hB : ∀ t, 1 ≤ t → t < j - i → ∃ c, t + c < j ∧
      (∀ e < c, x (Fin.ofNat k (t + e)) = x (Fin.ofNat k e)) ∧
      x (Fin.ofNat k c) < x (Fin.ofNat k (t + c)))
    (hgt : x (Fin.ofNat k i) < x (Fin.ofNat k j)) :
    ∀ t, 1 ≤ t → t < j + 1 → ∃ c, t + c < j + 1 ∧
      (∀ e < c, x (Fin.ofNat k (t + e)) = x (Fin.ofNat k e)) ∧
      x (Fin.ofNat k c) < x (Fin.ofNat k (t + c)) := by
  have hAr : ∀ e, j - i + e < j → x (Fin.ofNat k (j - i + e)) = x (Fin.ofNat k e) := by
    intro e he
    have := hA (j - i + e) (by omega) he
    rwa [show j - i + e - (j - i) = e by omega] at this
  have P : ∀ d, d ≤ i → ∃ c, j - i + d + c ≤ j ∧
      (∀ e < c, x (Fin.ofNat k (j - i + d + e)) = x (Fin.ofNat k e)) ∧
      x (Fin.ofNat k c) < x (Fin.ofNat k (j - i + d + c)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro hd
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · refine ⟨i, by omega, fun e he => ?_, ?_⟩
      · rw [Nat.add_zero]
        exact hAr e (by omega)
      · rw [Nat.add_zero, show j - i + i = j by omega]
        exact hgt
    · have hQ : ∃ c, d + c ≤ j ∧ (∀ e < c, x (Fin.ofNat k (d + e)) = x (Fin.ofNat k e)) ∧
          x (Fin.ofNat k c) < x (Fin.ofNat k (d + c)) := by
        by_cases hdr : d < j - i
        · obtain ⟨c, hc1, hc2, hc3⟩ := hB d hdpos hdr
          exact ⟨c, hc1.le, hc2, hc3⟩
        · obtain ⟨c, hc1, hc2, hc3⟩ := ih (d - (j - i)) (by omega) (by omega)
          refine ⟨c, by omega, fun e he => ?_, ?_⟩
          · have := hc2 e he
            rwa [show j - i + (d - (j - i)) + e = d + e by omega] at this
          · rwa [show j - i + (d - (j - i)) + c = d + c by omega] at hc3
      obtain ⟨c, hc1, hc2, hc3⟩ := hQ
      by_cases hlt : j - i + d + c < j
      · refine ⟨c, hlt.le, fun e he => ?_, ?_⟩
        · rw [show j - i + d + e = j - i + (d + e) by omega, hAr (d + e) (by omega)]
          exact hc2 e he
        · rw [show j - i + d + c = j - i + (d + c) by omega, hAr (d + c) (by omega)]
          exact hc3
      · refine ⟨i - d, by omega, fun e he => ?_, ?_⟩
        · rw [show j - i + d + e = j - i + (d + e) by omega, hAr (d + e) (by omega)]
          exact hc2 e (by omega)
        · rw [show j - i + d + (i - d) = j by omega]
          rcases Nat.lt_or_ge (i - d) c with hc' | hc'
          · have := hc2 (i - d) hc'
            rw [show d + (i - d) = i by omega] at this
            rw [← this]
            exact hgt
          · have hceq : c = i - d := by omega
            subst hceq
            rw [show d + (i - d) = i by omega] at hc3
            exact lt_trans hc3 hgt
  intro t ht1 ht2
  by_cases htr : t < j - i
  · obtain ⟨c, hc1, hc2, hc3⟩ := hB t ht1 htr
    exact ⟨c, by omega, hc2, hc3⟩
  · obtain ⟨c, hc1, hc2, hc3⟩ := P (t - (j - i)) (by omega)
    refine ⟨c, by omega, fun e he => ?_, ?_⟩
    · have := hc2 e he
      rwa [show j - i + (t - (j - i)) + e = t + e by omega] at this
    · rwa [show j - i + (t - (j - i)) + c = t + c by omega] at hc3

private theorem scanLoop_spec [NeZero k] (x : Fin k → Fin σ) :
    ∀ f j i, ScanInv x j i → f + j = 2 * k → ((scanLoop x f j i).1 = true ↔ LexMinNat x) := by
  have hk0 := NeZero.ne k
  intro f
  induction f with
  | zero =>
    intro j i hinv hf
    obtain ⟨-, -, hik, hT, -, -⟩ := hinv
    omega
  | succ f ih =>
    intro j i hinv hf
    obtain ⟨hj1, hij, hik, hT, hA, hB⟩ := hinv
    have hAr : ∀ e, j - i + e < j → x (Fin.ofNat k (j - i + e)) = x (Fin.ofNat k e) := by
      intro e he
      have := hA (j - i + e) (by omega) he
      rwa [show j - i + e - (j - i) = e by omega] at this
    by_cases hlt : x (Fin.ofNat k j) < x (Fin.ofNat k i)
    · have hs : scanStep x j i = Sum.inl false := by
        unfold scanStep
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      simp only [scanLoop, hs, Bool.false_eq_true, false_iff]
      intro hmin
      refine absurd (hmin (j - i))
        (not_le.2 (lt_rot_of_smaller x (j - i) i hik (fun e he => hAr e (by omega)) ?_))
      rw [show j - i + i = j by omega]
      exact hlt
    · by_cases hgt : x (Fin.ofNat k i) < x (Fin.ofNat k j)
      · have hB' := greater_B hij hA hB hgt
        by_cases hret : k - 1 ≤ j
        · have hs : scanStep x j i = Sum.inl true := by
            unfold scanStep
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
              ite_eq_left_of_eq_true _ _ (eq_true hgt),
              ite_eq_left_of_eq_true _ _ (eq_true ⟨hret, Nat.zero_mod k⟩)]
          simp only [scanLoop, hs, true_iff]
          intro t
          rw [show Fin.ofNat k t = Fin.ofNat k (t % k) from
            Fin.ext (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_mod])]
          rcases Nat.eq_zero_or_pos (t % k) with h0 | hpos
          · rw [h0, ofNat_zero']
            simp
          · have hmod := Nat.mod_lt t (Nat.pos_of_ne_zero hk0)
            obtain ⟨c, -, hc2, hc3⟩ := hB' (t % k) hpos (by omega)
            exact lex_le_of_witness x _ c hc2 fun _ => hc3
        · have hs : scanStep x j i = Sum.inr 0 := by
            unfold scanStep
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
              ite_eq_left_of_eq_true _ _ (eq_true hgt),
              ite_eq_right_of_eq_false _ _ (eq_false fun h => hret h.1)]
          simp only [scanLoop, hs]
          refine ih (j + 1) 0 ⟨by omega, by omega, by omega, by omega,
            fun t ht1 ht2 => by omega, fun t ht1 ht2 => hB' t ht1 (by omega)⟩ (by omega)
      · have heq : x (Fin.ofNat k i) = x (Fin.ofNat k j) :=
          le_antisymm (not_lt.1 hlt) (not_lt.1 hgt)
        by_cases hret : k - 1 ≤ j ∧ (i + 1) % k = 0
        · have hs : scanStep x j i = Sum.inl true := by
            unfold scanStep
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
              ite_eq_right_of_eq_false _ _ (eq_false hgt),
              ite_eq_left_of_eq_true _ _ (eq_true hret)]
          simp only [scanLoop, hs, true_iff]
          have hik1 : i + 1 = k := by
            by_contra hne
            have : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
            omega
          have hperiod : ∀ q, x (Fin.ofNat k (j - i + q)) = x (Fin.ofNat k q) := by
            intro q
            rw [show Fin.ofNat k (j - i + q) = Fin.ofNat k (j - i + q % k) from
                Fin.ext (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod]),
              show Fin.ofNat k q = Fin.ofNat k (q % k) from
                Fin.ext (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_mod])]
            have hq := Nat.mod_lt q (Nat.pos_of_ne_zero hk0)
            by_cases hqi : q % k < i
            · exact hAr _ (by omega)
            · rw [show q % k = i by omega, show j - i + i = j by omega, heq]
          intro t
          induction t using Nat.strong_induction_on with
          | _ t iht =>
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · rw [ofNat_zero']
            simp
          · by_cases htr : t < j - i
            · obtain ⟨c, -, hc2, hc3⟩ := hB t htpos htr
              exact lex_le_of_witness x t c hc2 fun _ => hc3
            · have hrot : (fun p => x (p + Fin.ofNat k t)) =
                  fun p => x (p + Fin.ofNat k (t - (j - i))) := by
                funext p
                rw [shift_val_eq x, shift_val_eq x, ← hperiod ((p : ℕ) + (t - (j - i))),
                  show j - i + ((p : ℕ) + (t - (j - i))) = p + t by omega]
              rw [hrot]
              exact iht _ (by omega)
        · have hs : scanStep x j i = Sum.inr (i + 1) := by
            unfold scanStep
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt),
              ite_eq_right_of_eq_false _ _ (eq_false hgt),
              ite_eq_right_of_eq_false _ _ (eq_false hret)]
          simp only [scanLoop, hs]
          have hik1 : i + 1 < k := by
            by_contra hge
            have hik1 : i + 1 = k := by omega
            exact hret ⟨by omega, by rw [hik1, Nat.mod_self]⟩
          refine ih (j + 1) (i + 1) ⟨by omega, by omega, hik1, by omega, ?_, ?_⟩ (by omega)
          · intro t ht1 ht2
            rw [show j + 1 - (i + 1) = j - i by omega] at ht1 ⊢
            rcases Nat.lt_or_ge t j with htj | htj
            · exact hA t ht1 htj
            · obtain rfl : t = j := by omega
              rw [show t - (t - i) = i by omega]
              exact heq.symm
          · intro t ht1 ht2
            rw [show j + 1 - (i + 1) = j - i by omega] at ht2
            obtain ⟨c, hc1, hc2, hc3⟩ := hB t ht1 ht2
            exact ⟨c, by omega, hc2, hc3⟩

/-- **The scan decides lexicographic minimality.** For $k \ne 0$ and every word `x` of length $k$
over `Fin σ`, `(lexScan x).1 = true` exactly when `toLex x ≤ toLex y` for every rotation
`y ∈ tupleRotationOrbit x`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, proof of Proposition 1 (lines 9–15 of
Algorithm 1). -/
theorem lexScan_fst_eq_true_iff [NeZero k] (x : Fin k → Fin σ) :
    (lexScan x).1 = true ↔ ∀ y ∈ tupleRotationOrbit x, toLex x ≤ toLex y := by
  have hk := NeZero.ne k
  have h := scanLoop_spec x (2 * k - 1) 1 0 ⟨le_rfl, by omega, by omega, by omega,
    fun t ht1 ht2 => by omega, fun t ht1 ht2 => by omega⟩ (by omega)
  refine h.trans ⟨fun hmin y hy => ?_, fun hmin t => hmin _ (shift_mem_orbit x _)⟩
  obtain ⟨c, rfl⟩ := mem_orbit_iff.1 hy
  have := hmin c
  rwa [ofNat_val'] at this

private theorem scanLoop_snd_le [NeZero k] (x : Fin k → Fin σ) :
    ∀ f j i, (scanLoop x f j i).2 ≤ f := by
  intro f
  induction f with
  | zero =>
    intro j i
    simp [scanLoop]
  | succ f ih =>
    intro j i
    simp only [scanLoop]
    rcases scanStep x j i with b | i'
    · simp
    · have := ih (j + 1) i'
      simp only
      omega

/-- **The scan runs at most 2k − 1 iterations.** For $k \ne 0$ and every word `x` of length $k$ over
`Fin σ`, `(lexScan x).2 ≤ 2 * k - 1`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, proof of Proposition 1. -/
theorem lexScan_snd_le [NeZero k] (x : Fin k → Fin σ) : (lexScan x).2 ≤ 2 * k - 1 :=
  scanLoop_snd_le x _ _ _

/-- **Correctness of Algorithm 1.** For $k \ne 0$ and every word `x` of length $k$ over `Fin σ`,
`mdsMembership x = true` exactly when `x ∈ mykkeltveitSet σ k`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Proposition 1. -/
theorem mdsMembership_eq_true_iff [NeZero k] (x : Fin k → Fin σ) :
    mdsMembership x = true ↔ x ∈ mykkeltveitSet σ k := by
  unfold mdsMembership
  by_cases hpos : 0 < embeddingIm x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos), decide_eq_true_iff]
    constructor
    · intro h
      exact Or.inl ⟨hpos, h⟩
    · rintro (⟨-, h⟩ | ⟨hz, -⟩)
      · exact h
      · exact absurd (hz x (self_mem_tupleRotationOrbit x)) hpos.ne'
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
    by_cases hz : embeddingIm x = 0 ∧ embeddingIm (rotateRight x) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), lexScan_fst_eq_true_iff]
      constructor
      · intro h
        exact Or.inr ⟨forall_embeddingIm_eq_zero_of_rotateRight hz.1 hz.2, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h hpos
        · exact h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      simp only [Bool.false_eq_true, false_iff]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hpos h
      · exact hz ⟨h x (self_mem_tupleRotationOrbit x), h _ (rotateRight_mem_orbit x)⟩

/-- **Algorithm 1 runs in linear time.** For $k \ne 0$ and every word `x` of length $k$ over
`Fin σ`, `mdsMembershipCost x ≤ 6 * k`.

Source: D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient
minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023),
1154–1161, Methods, Decycling-set-based minimizer orders, Proposition 1 and its proof. -/
theorem mdsMembershipCost_le [NeZero k] (x : Fin k → Fin σ) : mdsMembershipCost x ≤ 6 * k := by
  unfold mdsMembershipCost
  have := lexScan_snd_le x
  split <;> omega

end

end Domains.Biology.ComputationalBiology.MykkeltveitDecyclingSet
