/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.ReducedTraceSets
public import MathlibExt.NumberTheory.Rat.HasseMinkowski

/-!
# The real reduced-trace sets and the local-global principle for $S_{a,b}$

For $a, b$ in a field $K$, `QuaternionAlgebra.reducedTraceSet K a b` is the set $S_{a,b}(K)$ of
reduced traces $2x_1$ of the elements of reduced norm
$x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 = 1$ of `ℍ[K,a,b]`. This file proves two of the facts in
J. Koenigsmann's proof of his Proposition 6:

* Fact (c), `QuaternionAlgebra.reducedTraceSet_real_eq_univ` and
  `QuaternionAlgebra.reducedTraceSet_real_eq_Icc`: $S_{a,b}(\mathbb{R}) = \mathbb{R}$ if $a > 0$
  or $b > 0$, and $S_{a,b}(\mathbb{R}) = [-2, 2]$ if $a, b < 0$;
* Fact (e), `Rat.mem_reducedTraceSet_iff_forall_local` and `Rat.mem_reducedTraceSet_iff`: for
  $a, b \in \mathbb{Q}^\times$, a rational $s$ lies in $S_{a,b}$ if and only if it lies in
  $S_{a,b}(\mathbb{R})$ and in every $S_{a,b}(\mathbb{Q}_p)$, and it suffices to ask this at the
  places of $\Delta_{a,b}$.

Both rest on `QuaternionAlgebra.mem_reducedTraceSet_iff_exists_ternary`: $s \in S_{a,b}(K)$ if and
only if the ternary form $-a x_2^2 - b x_3^2 + ab x_4^2$ takes the value $1 - s^2/4$. Fact (e) is
then the Hasse–Minkowski theorem for this form (`Rat.exists_diagonal_eq_iff_forall_local`).

Reference: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, Facts (c)
and (e), p. 5, and the sentence after them, p. 6.
-/

set_option autoImplicit false

@[expose] public section

namespace QuaternionAlgebra

variable {K : Type*} [Field K]

/-- **$2 \in S_{a,b}$.** For $a, b$ in a field $K$, $2$ is the reduced trace of the element $1$ of
reduced norm $1$, so $2 \in S_{a,b}(K)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 7: "If
$t = \pm 4$ then, clearly, $t = \pm 2 \pm 2 \in S_{a,b} + S_{a,b} = T_{a,b}$." -/
theorem two_mem_reducedTraceSet (a b : K) : (2 : K) ∈ reducedTraceSet K a b :=
  ⟨1, 0, 0, 0, by ring, by ring⟩

/-- **$-2 \in S_{a,b}$.** For $a, b$ in a field $K$, $-2$ is the reduced trace of the element $-1$
of reduced norm $1$, so $-2 \in S_{a,b}(K)$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 7: "If
$t = \pm 4$ then, clearly, $t = \pm 2 \pm 2 \in S_{a,b} + S_{a,b} = T_{a,b}$." -/
theorem neg_two_mem_reducedTraceSet (a b : K) : (-2 : K) ∈ reducedTraceSet K a b :=
  neg_mem_reducedTraceSet_iff.2 (two_mem_reducedTraceSet a b)

/-- **$S_{a,b}$ through a ternary form.** For $a, b$ in a field $K$ of characteristic $0$ and
$s \in K$, $s \in S_{a,b}(K)$ if and only if $-a x_2^2 - b x_3^2 + ab x_4^2 = 1 - s^2/4$ has a
solution in $K^3$: take $x_1 = s/2$ in $x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2 = 1$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Definition 4, p. 4:
"$S_{a,b} := \{2x_1 \in \mathbb{Q} \mid \exists x_2, x_3, x_4 \in \mathbb{Q} : x_1^2 - a x_2^2 -
b x_3^2 + ab x_4^2 = 1\}$", and p. 6: "(e) is a special case of the Hasse-Minkowski local-global
principle for representing rationals by quadratic forms." -/
theorem mem_reducedTraceSet_iff_exists_ternary [CharZero K] {a b s : K} :
    s ∈ reducedTraceSet K a b ↔
      ∃ x₂ x₃ x₄ : K, -a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 = 1 - s ^ 2 / 4 := by
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, h, rfl⟩
    exact ⟨x₂, x₃, x₄, by linear_combination h⟩
  · rintro ⟨x₂, x₃, x₄, h⟩
    exact ⟨s / 2, x₂, x₃, x₄, by linear_combination h, by ring⟩

/-- **Fact (c), indefinite case: $S_{a,b}(\mathbb{R}) = \mathbb{R}$.** Let $a, b$ be nonzero real
numbers with $a > 0$ or $b > 0$. Then every real number is the reduced trace of an element of
reduced norm $1$ of `ℍ[ℝ,a,b]`.

The proof: for $a > 0$ the form $x_3^2 - a x_4^2$ takes every real value $d$, at
$x_3 = (d + 1)/2$, $x_4 = (d - 1)/(2\sqrt a)$; so $-b(x_3^2 - a x_4^2)$ takes the value
$1 - s^2/4$. The case $b > 0$ is symmetric.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, Fact (c),
p. 5: "$S_{a,b}(\mathbb{R}) = \mathbb{R}$ for $a > 0$ or $b > 0$", and p. 6: "(c) is a
straightforward computation". -/
theorem reducedTraceSet_real_eq_univ {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : 0 < a ∨ 0 < b) :
    reducedTraceSet ℝ a b = Set.univ := by
  refine Set.eq_univ_of_forall fun s => mem_reducedTraceSet_iff_exists_ternary.2 ?_
  set c := 1 - s ^ 2 / 4
  rcases h with ha' | hb'
  · have hs : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha'.le
    have hs0 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha').ne'
    set d := -c / b with hd
    refine ⟨0, (d + 1) / 2, (d - 1) / (2 * Real.sqrt a), ?_⟩
    have e : a * ((d - 1) / (2 * Real.sqrt a)) ^ 2 = (d - 1) ^ 2 / 4 := by
      rw [div_pow, mul_pow, hs]
      field_simp
      ring
    have e' : -b * d = c := by rw [hd]; field_simp
    linear_combination b * e + e'
  · have hs : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb'.le
    have hs0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb').ne'
    set d := -c / a with hd
    refine ⟨(d + 1) / 2, 0, (d - 1) / (2 * Real.sqrt b), ?_⟩
    have e : b * ((d - 1) / (2 * Real.sqrt b)) ^ 2 = (d - 1) ^ 2 / 4 := by
      rw [div_pow, mul_pow, hs]
      field_simp
      ring
    have e' : -a * d = c := by rw [hd]; field_simp
    linear_combination a * e + e'

/-- **Fact (c), definite case: $S_{a,b}(\mathbb{R}) = [-2, 2]$.** Let $a, b < 0$. Then the
reduced traces of the elements of reduced norm $1$ of `ℍ[ℝ,a,b]` are the real numbers in
$[-2, 2]$.

The proof: the norm form $x_1^2 - a x_2^2 - b x_3^2 + ab x_4^2$ is positive definite, so norm $1$
forces $x_1^2 \le 1$; conversely $-a x_2^2$ takes every value $1 - s^2/4 \ge 0$.

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, Fact (c),
p. 5: "$S_{a,b}(\mathbb{R}) = [-2, 2]$ for $a, b < 0$", and p. 6: "(c) is a straightforward
computation". -/
theorem reducedTraceSet_real_eq_Icc {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    reducedTraceSet ℝ a b = Set.Icc (-2) 2 := by
  ext s
  constructor
  · rintro ⟨x₁, x₂, x₃, x₄, h, rfl⟩
    have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    have h1 : x₁ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (neg_nonneg.2 ha.le) (sq_nonneg x₂),
        mul_nonneg (neg_nonneg.2 hb.le) (sq_nonneg x₃), mul_nonneg hab.le (sq_nonneg x₄)]
    constructor <;> nlinarith [sq_nonneg (x₁ - 1), sq_nonneg (x₁ + 1)]
  · rintro ⟨h1, h2⟩
    refine mem_reducedTraceSet_iff_exists_ternary.2 ?_
    have hc : 0 ≤ (1 - s ^ 2 / 4) / -a := div_nonneg (by nlinarith) (neg_nonneg.2 ha.le)
    refine ⟨Real.sqrt ((1 - s ^ 2 / 4) / -a), 0, 0, ?_⟩
    have ha0 : a ≠ 0 := ha.ne
    rw [Real.sq_sqrt hc]
    field_simp
    ring

end QuaternionAlgebra

namespace Rat

open QuaternionAlgebra

/-- The ternary condition of `QuaternionAlgebra.mem_reducedTraceSet_iff_exists_ternary`, for
rational coefficients over a field of characteristic $0$, as a diagonal form over `Fin 3`. -/
private theorem exists_diagonal_iff_exists_ternary {L : Type*} [Field L] [CharZero L]
    (a b s : ℚ) :
    (∃ x : Fin 3 → L, ∑ i, ((![-a, -b, a * b] i : ℚ) : L) * x i ^ 2 = ((1 - s ^ 2 / 4 : ℚ) : L)) ↔
      ∃ x₂ x₃ x₄ : L, -(a : L) * x₂ ^ 2 - (b : L) * x₃ ^ 2 + (a : L) * (b : L) * x₄ ^ 2 =
        1 - (s : L) ^ 2 / 4 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x 0, x 1, x 2, by linear_combination hx⟩
  · rintro ⟨x₂, x₃, x₄, h⟩
    exact ⟨![x₂, x₃, x₄], by simpa using by linear_combination h⟩

/-- **Fact (e), at every place.** Let $a, b \in \mathbb{Q}^\times$ and $s \in \mathbb{Q}$. Then
$s \in S_{a,b}$ if and only if $s \in S_{a,b}(\mathbb{R})$ and $s \in S_{a,b}(\mathbb{Q}_p)$ for
every prime $p$.

The proof applies the Hasse–Minkowski theorem (`Rat.exists_diagonal_eq_iff_forall_local`) to the
form $-a x_2^2 - b x_3^2 + ab x_4^2$ and the value $1 - s^2/4$
(`QuaternionAlgebra.mem_reducedTraceSet_iff_exists_ternary`).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6:
"(e) is a special case of the Hasse-Minkowski local-global principle for representing rationals
by quadratic forms." -/
theorem mem_reducedTraceSet_iff_forall_local {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (s : ℚ) :
    s ∈ reducedTraceSet ℚ a b ↔
      (s : ℝ) ∈ reducedTraceSet ℝ (a : ℝ) (b : ℝ) ∧
        ∀ (p : ℕ) [Fact p.Prime], (s : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  have hne : ∀ i, (![-a, -b, a * b] : Fin 3 → ℚ) i ≠ 0 := by
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using mul_ne_zero ha hb
  have hHM := exists_diagonal_eq_iff_forall_local ![-a, -b, a * b] hne (1 - s ^ 2 / 4)
  have hQ := exists_diagonal_iff_exists_ternary (L := ℚ) a b s
  simp only [Rat.cast_id] at hQ
  rw [mem_reducedTraceSet_iff_exists_ternary, mem_reducedTraceSet_iff_exists_ternary, ← hQ,
    hHM, exists_diagonal_iff_exists_ternary]
  refine and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun _ => ?_)
  rw [exists_diagonal_iff_exists_ternary, mem_reducedTraceSet_iff_exists_ternary]

/-- **Fact (e): $S_{a,b} = \mathbb{Q} \cap \bigcap_{p \in \Delta_{a,b}} S_{a,b}(\mathbb{Q}_p)$.**
Let $a, b \in \mathbb{Q}^\times$ and $s \in \mathbb{Q}$. Then $s \in S_{a,b}$ if and only if
$s \in S_{a,b}(\mathbb{Q}_p)$ for every prime $p \in \Delta_{a,b}$ (`Rat.quaternionRamifiedPrimes`)
and, when $\infty \in \Delta_{a,b}$, that is, $a < 0$ and $b < 0$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`), $s \in S_{a,b}(\mathbb{R}) = [-2, 2]$.

The places outside $\Delta_{a,b}$ impose nothing: there $S_{a,b}(\mathbb{Q}_p) = \mathbb{Q}_p$
(`Rat.reducedTraceSet_padic_eq_univ_of_not_mem_quaternionRamifiedPrimes`, Fact (a)) and
$S_{a,b}(\mathbb{R}) = \mathbb{R}$ (`QuaternionAlgebra.reducedTraceSet_real_eq_univ`, Fact (c)).

Source: J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93,
read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, Fact (e),
p. 5: "$S_{a,b}(\mathbb{Q}) = \mathbb{Q} \cap \bigcap_{p \in \Delta_{a,b}} S_{a,b}(\mathbb{Q}_p)$",
and p. 6: "(e) is a special case of the Hasse-Minkowski local-global principle for representing
rationals by quadratic forms." -/
theorem mem_reducedTraceSet_iff {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (s : ℚ) :
    s ∈ reducedTraceSet ℚ a b ↔
      (a < 0 ∧ b < 0 → s ∈ Set.Icc (-2) 2) ∧
        ∀ (p : ℕ) [Fact p.Prime], ⟨p, Fact.out⟩ ∈ quaternionRamifiedPrimes a b →
          (s : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] (a : ℚ_[p]) (b : ℚ_[p]) := by
  rw [mem_reducedTraceSet_iff_forall_local ha hb]
  refine and_congr ?_ (forall_congr' fun p => forall_congr' fun _ => ?_)
  · by_cases hab : a < 0 ∧ b < 0
    · rw [reducedTraceSet_real_eq_Icc (by exact_mod_cast hab.1) (by exact_mod_cast hab.2)]
      simp only [hab, and_self, forall_const, Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> first
        | exact_mod_cast h1 | exact_mod_cast h2
    · have h : 0 < (a : ℝ) ∨ 0 < (b : ℝ) := by
        rcases not_and_or.1 hab with h | h
        · exact Or.inl (by exact_mod_cast lt_of_le_of_ne (not_lt.1 h) (Ne.symm ha))
        · exact Or.inr (by exact_mod_cast lt_of_le_of_ne (not_lt.1 h) (Ne.symm hb))
      rw [reducedTraceSet_real_eq_univ (by exact_mod_cast ha) (by exact_mod_cast hb) h]
      simp [hab]
  · by_cases hp : (⟨p, Fact.out⟩ : Nat.Primes) ∈ quaternionRamifiedPrimes a b
    · exact ⟨fun h _ => h, fun h => h hp⟩
    · rw [reducedTraceSet_padic_eq_univ_of_not_mem_quaternionRamifiedPrimes hp]
      exact ⟨fun _ h => absurd h hp, fun _ => Set.mem_univ _⟩

end Rat
