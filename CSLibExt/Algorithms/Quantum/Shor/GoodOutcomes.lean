/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Shor.ContinuedFractions
public import CSLibExt.Algorithms.Quantum.Shor.OutcomeBound
public import Mathlib.Data.Nat.Totient

/-!
# Good outcomes of Shor's period finding

In Shor's order finding, a measured `c` with `0 ≤ c < q` is good for an integer `d` if
`|r c - d q| ≤ r/2`, where `r` is the order of the unit `x` modulo `N`. This file characterizes
good outcomes through the centered residue of `r c` modulo `q`, shows that the integer `d` is
unique, recovers `r` from a good `c` with `gcd(d, r) = 1` by continued fractions, and proves
Shor's bound `φ(r) / (3 r)` on the probability of measuring such a `c`.

The per-outcome bound `Cslib.Shor.exists_one_div_three_mul_sq_le_outcomeProb` and the
continued-fraction lemmas `Cslib.Shor.exists_convergent_eq_of_abs_sub_le` and
`Cslib.Shor.eq_of_abs_sub_le_of_lt` are main's; they are used here, not restated.

## References

[P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
quantum computer* (§5, equations (5.11)–(5.13) and the paragraphs after them, arXiv v2
pp. 18–19)][shor1997polynomial]
-/

@[expose] public section

namespace Cslib.Shor

/-- **Centered residue.** For an integer `m` and a modulus `q`, the centered residue of `m`
modulo `q` is the representative of `m` modulo `q` in `(-q/2, q/2]`: the ordinary residue
`m % q` if `2 (m % q) ≤ q`, and `m % q - q` otherwise.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, the residue of rc modulo q in (5.11))][shor1997polynomial]. -/
def centeredResidue (m : ℤ) (q : ℕ) : ℤ :=
  if (q : ℤ) < 2 * (m % q) then m % q - q else m % q

/-- **Good outcome for a numerator.** For the order `r`, the modulus `q`, an outcome `c` and an
integer `d`, the outcome `c` is good for `d` if `|r c - d q| ≤ r/2`, written `2 |r c - d q| ≤ r`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, equation (5.12))][shor1997polynomial]. -/
def IsGoodFor (r q c : ℕ) (d : ℤ) : Prop :=
  2 * |(r : ℤ) * c - d * q| ≤ r

/-- **Good outcome.** For the order `r` and the modulus `q`, an outcome `c` is good if it is good
for some integer `d`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, "if there is a d such that" (5.12))][shor1997polynomial]. -/
def IsGood (r q c : ℕ) : Prop :=
  ∃ d : ℤ, IsGoodFor r q c d

/-- **Range of the centered residue.** For `q > 0` the centered residue `ρ` of `m` modulo `q`
satisfies `-q < 2 ρ ≤ q`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, the residue of rc modulo q in (5.11))][shor1997polynomial]; derived
here. -/
theorem centeredResidue_bounds {q : ℕ} (hq : 0 < q) (m : ℤ) :
    -(q : ℤ) < 2 * centeredResidue m q ∧ 2 * centeredResidue m q ≤ q := by
  have h0 := Int.emod_nonneg m (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos m (by exact_mod_cast hq : (0 : ℤ) < q)
  unfold centeredResidue
  split_ifs with h <;> omega

/-- **The centered residue is a residue.** The modulus `q` divides `m - ρ` for the centered residue
`ρ` of `m` modulo `q`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, the residue of rc modulo q in (5.11))][shor1997polynomial]; derived
here. -/
theorem dvd_sub_centeredResidue (q : ℕ) (m : ℤ) : (q : ℤ) ∣ m - centeredResidue m q := by
  have h := Int.emod_add_mul_ediv m q
  unfold centeredResidue
  split_ifs
  · exact ⟨m / q + 1, by linarith⟩
  · exact ⟨m / q, by linarith⟩

/-- **The centered residue is the only representative in `(-q/2, q/2]`.** For `q > 0`, if `q`
divides `m - t` and `-q < 2 t ≤ q`, then `t` is the centered residue of `m` modulo `q`.

Source: derived here, for the residue `{rc}_q` of [P. W. Shor, *Polynomial-time algorithms for
prime factorization and discrete logarithms on a quantum computer* (§5,
(5.11))][shor1997polynomial]. -/
theorem eq_centeredResidue {q : ℕ} (hq : 0 < q) {m t : ℤ} (h₁ : -(q : ℤ) < 2 * t)
    (h₂ : 2 * t ≤ q) (hdvd : (q : ℤ) ∣ m - t) : t = centeredResidue m q := by
  obtain ⟨h₃, h₄⟩ := centeredResidue_bounds hq m
  obtain ⟨a, ha⟩ := hdvd
  obtain ⟨b, hb⟩ := dvd_sub_centeredResidue q m
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hdiff : centeredResidue m q - t = q * (a - b) := by linarith
  have hlt : |q * (a - b)| < q := by rw [← hdiff, abs_lt]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hqz] at hlt
  have : a - b = 0 := by
    by_contra hne
    have : 1 ≤ |a - b| := Int.one_le_abs hne
    nlinarith
  rw [this, mul_zero] at hdiff
  linarith

/-- **Goodness for a numerator through the centered residue.** Let `r < q`. An outcome `c` is
good for `d` exactly when the centered residue `ρ` of `r c` modulo `q` satisfies `|ρ| ≤ r/2` and
`d q = r c - ρ`; so `d = (r c - ρ) / q` is determined by `c`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, (5.11) and (5.12))][shor1997polynomial]; the statement is derived
here. -/
theorem isGoodFor_iff {r q c : ℕ} {d : ℤ} (hrq : r < q) :
    IsGoodFor r q c d ↔ 2 * |centeredResidue ((r : ℤ) * c) q| ≤ r ∧
      d * q = (r : ℤ) * c - centeredResidue ((r : ℤ) * c) q := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le r) hrq
  have hrqz : (r : ℤ) < q := by exact_mod_cast hrq
  constructor
  · intro h
    unfold IsGoodFor at h
    have habs := abs_le.1 (show |(r : ℤ) * c - d * q| ≤ r / 2 + r / 2 + 1 by omega)
    have ht : (r : ℤ) * c - d * q = centeredResidue ((r : ℤ) * c) q := by
      apply eq_centeredResidue hq
      · have := neg_abs_le ((r : ℤ) * c - d * q); omega
      · have := le_abs_self ((r : ℤ) * c - d * q); omega
      · exact ⟨d, by ring⟩
    rw [← ht]
    exact ⟨h, by ring⟩
  · rintro ⟨h, hd⟩
    unfold IsGoodFor
    have : (r : ℤ) * c - d * q = centeredResidue ((r : ℤ) * c) q := by rw [hd]; ring
    rw [this]
    exact h

/-- **Goodness through the centered residue.** Let `r < q`. An outcome `c` is good exactly when
the centered residue of `r c` modulo `q` lies in `[-r/2, r/2]`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, the equivalence of (5.11) and (5.12))][shor1997polynomial]. -/
theorem isGood_iff {r q c : ℕ} (hrq : r < q) :
    IsGood r q c ↔ 2 * |centeredResidue ((r : ℤ) * c) q| ≤ r := by
  constructor
  · rintro ⟨d, hd⟩
    exact ((isGoodFor_iff hrq).1 hd).1
  · intro h
    obtain ⟨d, hd⟩ := dvd_sub_centeredResidue q ((r : ℤ) * c)
    exact ⟨d, (isGoodFor_iff hrq).2 ⟨h, by rw [hd]; ring⟩⟩

/-- **The numerator of a good outcome is unique.** Let `r < q`. If an outcome `c` is good for `d`
and for `d'`, then `d = d'`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, (5.12))][shor1997polynomial]; derived here (`r/2 < q/2`). -/
theorem IsGoodFor.unique {r q c : ℕ} {d d' : ℤ} (hrq : r < q) (h : IsGoodFor r q c d)
    (h' : IsGoodFor r q c d') : d = d' := by
  have hq : (0 : ℤ) < q := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le r) hrq
  have e := ((isGoodFor_iff hrq).1 h).2
  have e' := ((isGoodFor_iff hrq).1 h').2
  have : d * q = d' * q := by rw [e, e']
  exact mul_right_cancel₀ hq.ne' this

/-- Outcome probabilities are nonnegative. -/
theorem outcomeProb_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y] (q : ℕ) (f : ℕ → Y)
    (c : Fin q) (y : Y) : 0 ≤ outcomeProb q f c y := by
  unfold outcomeProb
  positivity

/-- **Each numerator has a good outcome.** For `0 < r < q` and `d < r`, the rounding
`c = ⌊(2 d q + r) / (2 r)⌋` of `d q / r` is good for `d` and less than `q`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, "Each of these fractions d/r is close to one fraction c/q with
|c/q - d/r| ≤ 1/2q")][shor1997polynomial]; derived here. -/
theorem isGoodFor_roundOutcome {r q d : ℕ} (hr : 0 < r) (hrq : r < q) (hd : d < r) :
    IsGoodFor r q ((2 * d * q + r) / (2 * r)) d ∧ (2 * d * q + r) / (2 * r) < q := by
  set c := (2 * d * q + r) / (2 * r) with hc
  have h1 : 2 * r * c ≤ 2 * d * q + r := Nat.mul_div_le (2 * d * q + r) (2 * r)
  have h2 : 2 * d * q + r < 2 * r * c + 2 * r := by
    have := Nat.lt_mul_div_succ (2 * d * q + r) (show 0 < 2 * r by omega)
    rw [hc]; nlinarith [this]
  have hdq : d * q + q ≤ r * q := by nlinarith
  refine ⟨?_, ?_⟩
  · unfold IsGoodFor
    have h1' : (2 * r * c : ℤ) ≤ 2 * d * q + r := by exact_mod_cast h1
    have h2' : (2 * d * q + r : ℤ) < 2 * r * c + 2 * r := by exact_mod_cast h2
    rw [show (2 : ℤ) * |(r : ℤ) * c - d * q| = |2 * ((r : ℤ) * c - d * q)| by
      rw [abs_mul, abs_two]]
    rw [abs_le]
    constructor <;> nlinarith
  · by_contra hcq
    have hcq' : q ≤ c := Nat.le_of_not_lt hcq
    nlinarith

/-- For `1 < N`, every unit of `ZMod N` has order less than `N`. (Main proves this as a private
lemma in `OutcomeBound`.) -/
theorem orderOf_units_lt {N : ℕ} (hN : 1 < N) (x : (ZMod N)ˣ) : orderOf x < N := by
  have : NeZero N := ⟨by omega⟩
  calc orderOf x ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    _ = N.totient := ZMod.card_units_eq_totient N
    _ < N := Nat.totient_lt N hN

/-- **Continued fractions recover the order from a good outcome.** Let `1 < N`, let `x` be a unit
of `ZMod N` of order `r`, let `N ^ 2 ≤ q`, and let `c` be good for `d` with `gcd(d, r) = 1`. Then
`|c/q - d/r| ≤ 1/(2q)`, the fraction `d/r` is a convergent of the continued fraction expansion of
`c/q`, and `r` is its denominator in lowest terms.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, (5.13) and the two paragraphs after it)][shor1997polynomial]; the
convergent property is main's `exists_convergent_eq_of_abs_sub_le`. -/
theorem IsGoodFor.order_recovery {N : ℕ} (hN : 1 < N) (x : (ZMod N)ˣ) {q c : ℕ} {d : ℤ}
    (hq : N ^ 2 ≤ q) (h : IsGoodFor (orderOf x) q c d) (hd : Int.gcd d (orderOf x) = 1) :
    |(c : ℝ) / q - d / orderOf x| ≤ 1 / (2 * q) ∧
      (∃ k, ((d : ℚ) / orderOf x : ℚ) = ((c : ℝ) / q).convergent k) ∧
      ((d : ℚ) / orderOf x).den = orderOf x := by
  have : NeZero N := ⟨by omega⟩
  set r := orderOf x with hr
  have hrpos : 0 < r := orderOf_pos x
  have hrN : r < N := orderOf_units_lt hN x
  have hqpos : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hbound : |(c : ℝ) / q - d / r| ≤ 1 / (2 * q) := by
    unfold IsGoodFor at h
    have hR : 2 * |(((r : ℤ) * c - d * q : ℤ) : ℝ)| ≤ r := by exact_mod_cast h
    have heq : (c : ℝ) / q - d / r = (((r : ℤ) * c - d * q : ℤ) : ℝ) / (r * q) := by
      push_cast
      field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hrR hqR), div_le_div_iff₀ (mul_pos hrR hqR)
      (by positivity)]
    nlinarith
  refine ⟨hbound, exists_convergent_eq_of_abs_sub_le _ hq hrpos hrN hbound, ?_⟩
  have hden := Rat.den_div_eq_of_coprime (a := d) (b := (r : ℤ)) (by exact_mod_cast hrpos)
    (by rw [Int.natAbs_natCast]; exact hd)
  have : ((d : ℚ) / (r : ℕ)) = ((d : ℚ) / ((r : ℤ) : ℚ)) := by push_cast; rfl
  rw [this]
  exact_mod_cast hden

open scoped Classical in
/-- **Shor's bound on recovering the order.** There is `N₀` such that for every `N ≥ N₀`, every
unit `x` of `ZMod N` of order `r` and every `q` with `N ^ 2 ≤ q`, the probability that the
measured `c` of Shor's state with second register `x ^ a` in `ZMod N` is good for some integer `d`
with `gcd(d, r) = 1` is at least `φ(r) / (3 r)`: the sum of `outcomeProb` over the outcomes
`(c, y)` with such a `c` is at least `φ(r) / (3 r)`. As in the source, `N₀` exists but is not
given. The source takes `q` to be the power of `2` with `N ^ 2 ≤ q < 2 N ^ 2`; only `N ^ 2 ≤ q` is
used, as in main's per-outcome bound.

The proof counts the source's `r φ(r)` states: for each of the `φ(r)` numerators `0 ≤ d < r`
prime to `r` the rounding of `d q / r` is a good outcome, distinct `d` give distinct outcomes
(`IsGoodFor.unique`), the `r` values `x ^ k` with `k < r` are distinct, and each such state has
probability at least `1 / (3 r ^ 2)` by main's `exists_one_div_three_mul_sq_le_outcomeProb`.

Source: [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms
on a quantum computer* (§5, the paragraph counting the states that enable us to compute
r)][shor1997polynomial]. -/
theorem exists_totient_div_le_sum_outcomeProb :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (x : (ZMod N)ˣ) (q : ℕ), N ^ 2 ≤ q →
      ((orderOf x).totient : ℝ) / (3 * orderOf x) ≤
        ∑ c : Fin q, ∑ y : ZMod N,
          if ∃ d : ℤ, Int.gcd d (orderOf x) = 1 ∧ IsGoodFor (orderOf x) q c d then
            outcomeProb q (fun a => (x : ZMod N) ^ a) c y else 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_one_div_three_mul_sq_le_outcomeProb
  refine ⟨max N₀ 2, fun N _ hN x q hq => ?_⟩
  have hN₀N : N₀ ≤ N := le_trans (Nat.le_max_left _ _) hN
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans (Nat.le_max_right _ _) hN)
  set r := orderOf x with hr
  have hrpos : 0 < r := orderOf_pos x
  have hrN : r < N := orderOf_units_lt hN1 x
  have hrq : r < q := lt_of_lt_of_le hrN (le_trans (Nat.le_self_pow (by norm_num) N) hq)
  set f : ℕ → ZMod N := fun a => (x : ZMod N) ^ a with hf
  -- The good outcome for a numerator `d < r`.
  let g : ℕ → Fin q := fun d =>
    if h : d < r then ⟨(2 * d * q + r) / (2 * r), (isGoodFor_roundOutcome hrpos hrq h).2⟩
    else ⟨0, lt_of_le_of_lt (Nat.zero_le r) hrq⟩
  have hg : ∀ d < r, IsGoodFor r q (g d) d := fun d hd => by
    simp only [g, hd, ↓reduceDIte]
    exact (isGoodFor_roundOutcome hrpos hrq hd).1
  set D := (Finset.range r).filter r.Coprime with hD
  have hDcard : D.card = r.totient := (Nat.totient_eq_card_coprime r).symm
  have hgD : Set.InjOn g D := by
    intro d hd d' hd' hdd
    simp only [hD, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hd hd'
    have h1 := hg d hd.1
    have h2 := hg d' hd'.1
    rw [hdd] at h1
    exact_mod_cast IsGoodFor.unique hrq h1 h2
  set K := (Finset.range r).image f with hK
  have hfK : Set.InjOn f (Finset.range r) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have : x ^ a = x ^ b := by
      apply Units.val_injective
      simpa [hf] using hab
    exact pow_injOn_Iio_orderOf ha hb this
  have hKcard : K.card = r := by rw [hK, Finset.card_image_of_injOn hfK, Finset.card_range]
  -- Each of the `r φ(r)` states has probability at least `1 / (3 r ^ 2)`.
  have hstate : ∀ d ∈ D, ∀ k < r, 1 / (3 * (r : ℝ) ^ 2) ≤ outcomeProb q f (g d) (f k) := by
    intro d hd k hk
    simp only [hD, Finset.mem_filter, Finset.mem_range] at hd
    exact hN₀ N hN₀N x q (g d) k d hq hk (hg d hd.1)
  have hinner : ∀ d ∈ D, (r : ℝ) * (1 / (3 * (r : ℝ) ^ 2)) ≤
      ∑ y : ZMod N, (if ∃ d' : ℤ, Int.gcd d' r = 1 ∧ IsGoodFor r q (g d) d' then
        outcomeProb q f (g d) y else 0) := by
    intro d hd
    have hcond : ∃ d' : ℤ, Int.gcd d' r = 1 ∧ IsGoodFor r q (g d) d' := by
      simp only [hD, Finset.mem_filter, Finset.mem_range] at hd
      refine ⟨d, ?_, hg d hd.1⟩
      rw [Int.gcd_natCast_natCast]
      exact Nat.Coprime.symm hd.2
    simp only [hcond, ↓reduceIte]
    calc (r : ℝ) * (1 / (3 * (r : ℝ) ^ 2)) = ∑ k ∈ Finset.range r, 1 / (3 * (r : ℝ) ^ 2) := by
          simp
      _ ≤ ∑ k ∈ Finset.range r, outcomeProb q f (g d) (f k) :=
          Finset.sum_le_sum fun k hk => hstate d hd k (Finset.mem_range.1 hk)
      _ = ∑ y ∈ K, outcomeProb q f (g d) y := (Finset.sum_image hfK).symm
      _ ≤ ∑ y : ZMod N, outcomeProb q f (g d) y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => outcomeProb_nonneg q f (g d) y
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  calc ((r.totient : ℕ) : ℝ) / (3 * r) = ∑ d ∈ D, (r : ℝ) * (1 / (3 * (r : ℝ) ^ 2)) := by
        rw [Finset.sum_const, hDcard, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ d ∈ D, ∑ y : ZMod N, (if ∃ d' : ℤ, Int.gcd d' r = 1 ∧ IsGoodFor r q (g d) d' then
          outcomeProb q f (g d) y else 0) := Finset.sum_le_sum hinner
    _ = ∑ c ∈ D.image g, ∑ y : ZMod N, (if ∃ d' : ℤ, Int.gcd d' r = 1 ∧ IsGoodFor r q c d' then
          outcomeProb q f c y else 0) := by rw [Finset.sum_image hgD]
    _ ≤ ∑ c : Fin q, ∑ y : ZMod N, (if ∃ d' : ℤ, Int.gcd d' r = 1 ∧ IsGoodFor r q c d' then
          outcomeProb q f c y else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => ?_
        refine Finset.sum_nonneg fun y _ => ?_
        split_ifs
        · exact outcomeProb_nonneg q f c y
        · exact le_rfl

end Cslib.Shor
