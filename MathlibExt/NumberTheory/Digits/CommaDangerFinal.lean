/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.CommaSequence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import MathlibExt.NumberTheory.Digits.CommaChildParent

/-!
# Final values in danger intervals and the reduced comma digraph

For `2 ≤ b`, `1 ≤ d < b` and `k > 2`, `commaDanger_final_iff_mem` characterizes the final
values in the danger interval below `d b^k`. All numbers in the interval have the same
leading digit, and a candidate strictly below the cutoff must use this digit and is
necessarily the least candidate.
Writing the offset with two base digits gives the exact condition for no such successor.

The comma map relates a starting value to a final value in the next danger interval. Its
reduced digraph records offsets and residues of the exponent, and
`commaReducedGraphEdge_degree_le_one` proves that for `b ≥ 2` each vertex has at most
one outgoing and at most one incoming edge. This does not assert well-definedness.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
  Journal of Integer Sequences 28 (2025), Article 25.5.5, §3.2, Lemma 6 (p. 6).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Dougherty/dough3.pdf
-/

namespace MetaMathlibExt

@[expose] public section

/-- The set `U(b, d)` of minimal `u`'s: `u = (r, s)_b = r b + s` with digits `r, s < b`,
`0 < s` and `r + s < b`, or `r + s = b` and `s < d`; for `d = 1` the condition is
`r + s ≤ b`, `0 < s`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Lemma 6 (c), (d). -/
public def commaDangerFinalSet (b d : ℕ) : Finset ℕ :=
  ((Finset.range b ×ˢ Finset.range b).filter fun p =>
      if d = 1 then p.1 + p.2 ≤ b ∧ 0 < p.2
      else (p.1 + p.2 < b ∧ 0 < p.2) ∨ (p.1 + p.2 = b ∧ p.2 < d)).image
    fun p => p.1 * b + p.2

/-- Characteristic values: `U(3, 1) = {1, 2, 4, 5, 7}` and `U(3, 2) = {1, 2, 4, 7}`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, the example after Lemma 6. -/
public theorem commaDangerFinalSet_three :
    commaDangerFinalSet 3 1 = {1, 2, 4, 5, 7} ∧ commaDangerFinalSet 3 2 = {1, 2, 4, 7} := by
  decide

end

end MetaMathlibExt

namespace MetaMathlibExt
namespace commaDangerFinalProof

-- There is a single possible leading digit throughout the interval below the cutoff.
private theorem msd_of_between {b d k m : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 2 < k) (hlo : d * b ^ k - b ^ 2 ≤ m) (hhi : m < d * b ^ k) :
    commaMsd b m = if d = 1 then b - 1 else d - 1 := by
  by_cases h : d = 1
  · subst d
    simp only [one_mul, ite_true] at hlo hhi ⊢
    let p := b ^ (k - 1)
    have hp : b ^ 2 ≤ p := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : b ^ k = b * p := by
      dsimp only [p]
      rw [← Nat.pow_succ' (m := b) (n := k - 1), show (k - 1).succ = k by omega]
    have hlast : (b - 1) * p ≤ m := by
      rw [Nat.sub_one_mul, ← hpow]
      omega
    have hple : p ≤ (b - 1) * p := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ b - 1 by omega)
    have hnext : m < b ^ (k - 1 + 1) := by
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    apply commaMsd_eq_of_pow_bounds (hple.trans hlast) hnext hlast
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b), ← hpow]
  · rw [ite_eq_right h]
    have hsq : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlast : (d - 1) * b ^ k ≤ m := by
      rw [Nat.sub_one_mul]
      omega
    have hpow : b ^ k ≤ m := by
      apply le_trans _ hlast
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (b ^ k) (show 1 ≤ d - 1 by omega)
    have hnext : m < b ^ (k + 1) := by
      rw [Nat.pow_succ']
      exact hhi.trans_le (Nat.mul_le_mul_right _ hdb.le)
    apply commaMsd_eq_of_pow_bounds hpow hnext hlast
    rwa [Nat.sub_add_cancel hd]

-- A candidate strictly below the cutoff is already the least candidate.
private theorem nonescaping_iff {b d k u : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hk : 2 < k) (hsq : u ≤ b ^ 2) :
    (IsCommaTerminal b (d * b ^ k - u) ∨
      ∀ m, IsCommaSucc b (d * b ^ k - u) m → d * b ^ k ≤ m) ↔
      u ≤ b * ((d * b ^ k - u) % b) + (if d = 1 then b - 1 else d - 1) := by
  let M := d * b ^ k
  let n := M - u
  let a := n + b * (n % b)
  let e := if d = 1 then b - 1 else d - 1
  change (IsCommaTerminal b n ∨ ∀ m, IsCommaSucc b n m → M ≤ m) ↔ u ≤ b * (n % b) + e
  have hbpow : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hbpow' : b ^ k ≤ M := by
    simpa only [M, Nat.one_mul] using Nat.mul_le_mul_right (b ^ k) hd
  have hn : n + u = M := Nat.sub_add_cancel (hsq.trans (hbpow.trans hbpow'))
  have hcut : M - b ^ 2 ≤ n := Nat.sub_le_sub_left hsq M
  have hnpos : 0 < n := by
    have h := Nat.pow_lt_pow_right (by omega : 1 < b) (show 2 < k from hk)
    omega
  have he : e < b := by dsimp only [e]; split <;> omega
  have hbelow (l : ℕ) (hl : a + l < M) : commaMsd b (a + l) = e :=
    msd_of_between hb hd hdb hk (hcut.trans (by dsimp only [a]; omega)) hl
  constructor
  · intro out
    by_contra! neq
    have ht : a + e < M := by dsimp only [a]; omega
    let y : Fin b := ⟨e, he⟩
    have hc : IsCommaCandidate b n y :=
      (isCommaCandidate_iff_of_pos hnpos).mpr (hbelow e ht)
    have next : IsCommaSucc b n (a + e) := by
      refine isCommaSucc_iff_isLeast.mpr ⟨y, ⟨hc, ?_⟩, rfl⟩
      intro z hzC
      apply le_of_not_gt
      intro hz
      change z.val < e at hz
      have hzC := (isCommaCandidate_iff_of_pos hnpos).mp hzC
      change commaMsd b (a + z.val) = z.val at hzC
      rw [hbelow z.val (by omega)] at hzC
      omega
    rcases out with hterm | hall
    · exact (next.not_isCommaTerminal hterm).elim
    · exact (not_le_of_gt ht) (hall _ next)
  · intro hnonesc
    right
    intro m hm
    by_contra! hm'
    obtain ⟨y, hy, rfl⟩ := isCommaSucc_iff_isLeast.mp hm
    change a + y.val < M at hm'
    have hy := (isCommaCandidate_iff_of_pos hnpos).mp hy.1
    change commaMsd b (a + y.val) = y.val at hy
    rw [hbelow y.val hm'] at hy
    dsimp only [a] at hm'
    omega

end commaDangerFinalProof
end MetaMathlibExt

namespace MetaMathlibExt
namespace commaDangerFinalProof

-- The cutoff is a multiple of the base. The last digit of the number below it
-- is the digitwise complement of the offset, with no borrow when the offset digit is zero.
private theorem sub_mod_of_dvd {b M u : ℕ} (hb : 0 < b) (hM : b ∣ M) (hu : u ≤ M) :
    (M - u) % b = if u % b = 0 then 0 else b - u % b := by
  let s := u % b
  let y := (M - u) % b
  change y = if s = 0 then 0 else b - s
  have hy : y < b := Nat.mod_lt _ hb
  have hs : s < b := Nat.mod_lt _ hb
  have h : (y + s) % b = 0 := by
    dsimp only [y, s]
    rw [← Nat.add_mod, Nat.sub_add_cancel hu, Nat.mod_eq_zero_of_dvd hM]
  by_cases hlt : y + s < b
  · rw [Nat.mod_eq_of_lt hlt] at h
    rw [ite_eq_left (by omega : s = 0)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : b ≤ y + s),
      Nat.mod_eq_of_lt (by omega : y + s - b < b)] at h
    rw [ite_eq_right (by omega : s ≠ 0)]
    omega

private theorem digit_conditions_iff {b d r s : ℕ} (hd : 1 ≤ d)
    (hdb : d < b) (hr : r < b) (hs : s < b) (hu : 0 < r * b + s) :
    (r * b + s ≤ b * (if s = 0 then 0 else b - s) + (if d = 1 then b - 1 else d - 1)) ↔
      (if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d)) := by
  let e := if d = 1 then b - 1 else d - 1
  have he : e < b := by dsimp only [e]; split <;> omega
  by_cases hz : s = 0
  · subst s
    simp only [Nat.add_zero, ite_true, Nat.mul_zero, Nat.zero_add, Nat.lt_irrefl, and_false,
      false_or] at hu ⊢
    have hr' : 1 ≤ r := Nat.pos_of_mul_pos_right hu
    have hle : b ≤ r * b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b hr'
    change (r * b ≤ e) ↔ _
    constructor
    · intro hc
      exact (not_lt_of_ge (hle.trans hc) he).elim
    · intro hc
      by_cases h : d = 1
      · rw [ite_eq_left h] at hc
        exact hc.elim
      · rw [ite_eq_right h] at hc
        exact (Nat.ne_of_lt hr hc.1).elim
  · rw [ite_eq_right hz, Nat.mul_comm b (b - s), ← not_lt]
    rw [Nat.mul_add_lt_iff_of_lt he hs]
    change (¬ (b - s < r ∨ b - s = r ∧ e < s)) ↔ _
    by_cases hd' : d = 1
    · rw [ite_eq_left hd']
      dsimp only [e]
      rw [ite_eq_left hd']
      omega
    · rw [ite_eq_right hd']
      dsimp only [e]
      rw [ite_eq_right hd']
      omega

-- Division and remainder give the unique two-digit representation of an offset.
private theorem two_digit_unique {b r s r' s' : ℕ} (hs : s < b) (hs' : s' < b)
    (h : r * b + s = r' * b + s') : r = r' ∧ s = s' := by
  have h₁ : ¬ (r * b + s < r' * b + s') := by omega
  have h₂ : ¬ (r' * b + s' < r * b + s) := by omega
  rw [Nat.mul_add_lt_iff_of_lt hs hs'] at h₁
  rw [Nat.mul_add_lt_iff_of_lt hs' hs] at h₂
  omega

end commaDangerFinalProof
end MetaMathlibExt

namespace MetaMathlibExt

open commaDangerFinalProof in
/-- For `1 ≤ d < b` and `k > 2`, the values `u` with `0 < u ≤ b²` such that `d b^k - u` is the
final value of a comma sequence in the interval `[d b^k - b², d b^k)` (it is terminal or its
successor is at least `d b^k`) are exactly `U(b, d)`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 6 (`jis-2025-25.5.5-lem-6`). -/
public theorem commaDanger_final_iff_mem (b d k u : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hdb : d < b) (hk : 2 < k) :
    (0 < u ∧ u ≤ b ^ 2 ∧ (IsCommaTerminal b (d * b ^ k - u) ∨
        ∀ m, IsCommaSucc b (d * b ^ k - u) m → d * b ^ k ≤ m)) ↔
      u ∈ commaDangerFinalSet b d := by
  let M := d * b ^ k
  let e := if d = 1 then b - 1 else d - 1
  have hb0 : 0 < b := by omega
  have he : e < b := by dsimp only [e]; split <;> omega
  have hsq : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hB : b ^ k ≤ M := by
    simpa only [M, Nat.one_mul] using Nat.mul_le_mul_right (b ^ k) hd
  have hM : b ∣ M := by
    refine ⟨d * b ^ (k - 1), ?_⟩
    dsimp only [M]
    conv_lhs => rw [show k = (k - 1).succ by omega, Nat.pow_succ']
    ac_rfl
  let r := u / b
  let s := u % b
  have hs : s < b := Nat.mod_lt _ hb0
  have hrep : r * b + s = u := by
    simpa only [r, s, Nat.mul_comm (u / b) b, Nat.add_comm] using Nat.mod_add_div u b
  have hcond (hu : 0 < u) (hU : u ≤ b ^ 2) (hr : r < b) :
      (IsCommaTerminal b (M - u) ∨ ∀ m, IsCommaSucc b (M - u) m → M ≤ m) ↔
      (if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d)) := by
    rw [nonescaping_iff hb hd hdb hk hU, sub_mod_of_dvd hb0 hM (hU.trans (hsq.trans hB))]
    change (u ≤ b * (if s = 0 then 0 else b - s) + e) ↔ _
    rw [← hrep]
    exact digit_conditions_iff hd hdb hr hs (by rwa [hrep])
  change (0 < u ∧ u ≤ b ^ 2 ∧ (IsCommaTerminal b (M - u) ∨
    ∀ m, IsCommaSucc b (M - u) m → M ≤ m)) ↔ _
  simp only [commaDangerFinalSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨hu, hU, hfinal⟩
    have hbound : u ≤ b * ((M - u) % b) + e :=
      (nonescaping_iff hb hd hdb hk hU).mp hfinal
    have hlt : b * ((M - u) % b) + e < b * b := by
      rw [Nat.mul_comm b ((M - u) % b)]
      exact (Nat.mul_add_lt_iff_of_lt he hb0).2 (Or.inl (Nat.mod_lt _ hb0))
    have hr : r < b := (Nat.div_lt_iff_lt_mul hb0).2 (hbound.trans_lt hlt)
    exact ⟨(r, s), ⟨⟨hr, hs⟩, (hcond hu hU hr).mp hfinal⟩, hrep⟩
  · rintro ⟨⟨r', s'⟩, ⟨⟨hr', hs'⟩, hmem⟩, heq⟩
    have hh := two_digit_unique hs hs' (hrep.trans heq.symm)
    have hr : r < b := by rwa [hh.1]
    have hdigit : if d = 1 then r + s ≤ b ∧ 0 < s
        else (r + s < b ∧ 0 < s) ∨ (r + s = b ∧ s < d) := by
      rwa [hh.1, hh.2]
    have hz : 0 < s := by
      by_cases hd' : d = 1
      · rw [ite_eq_left hd'] at hdigit
        exact hdigit.2
      · rw [ite_eq_right hd'] at hdigit
        omega
    have hu : 0 < u := by omega
    have hU : u ≤ b ^ 2 := by
      rw [← hrep, Nat.pow_two]
      exact ((Nat.mul_add_lt_iff_of_lt hs hb0).2 (Or.inl hr)).le
    exact ⟨hu, hU, (hcond hu hU hr).mpr hdigit⟩

/-! ## The reduced comma digraph

In base `b ≥ 2`, two proposed edges with a common source or target can be lifted to the same
sufficiently large exponent. Forward and backward uniqueness make the resulting finite paths
comparable, while finality within a danger interval rules out distinct comparable endpoints.
This proves the degree bounds, without proving the separate well-definedness claim of Lemma 10.

## References

* Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other Bases*,
  Journal of Integer Sequences 28 (2025), Article 25.5.5, pp. 1–18, §3.1 (display (3)),
  §3.3 (the comma map), §3.4 (Definition 9 and Lemma 10, pp. 10–11).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Dougherty/dough3.pdf
* Éric Angelini, Michael S. Branicky, Giovanni Resta, N. J. A. Sloane, and David W. Wilson,
  *The Comma Sequence: A Simple Sequence with Bizarre Properties*, The Fibonacci Quarterly
  62 (2024), no. 3, pp. 215–232, Lemma 5.3 (the parent formula `commaChild_parent_eq`).
-/

@[expose] public section

/-- The sum `∑ S_b(d, u)` of the arithmetic-progression cycle
`S_b(d, u) = ⟨((m d - u) mod b) b + d : 0 ≤ m < b / gcd(b, d)⟩` of comma differences.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, display (3). -/
public def commaCycleSum (b d u : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (b / Nat.gcd b d), (((((m * d : ℕ) : ℤ) - u) % b).toNat * b + d)

/-- **Computing a comma cycle sum from residues.** The cycle sum `commaCycleSum b d u` equals
the sum of the integer residues `(m * d - u) mod b` over `0 ≤ m < b / gcd(b, d)`, multiplied by
`b`, plus `d * (b / gcd(b, d))`. -/
public theorem commaCycleSum_eq_sum_residues_mul_add (b d u : ℕ) :
    commaCycleSum b d u =
      (∑ m ∈ Finset.range (b / Nat.gcd b d), ((((m * d : ℕ) : ℤ) - u) % b).toNat) * b +
        b / Nat.gcd b d * d := by
  simp only [commaCycleSum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_id]

/-- Characteristic value: `S_{10}(1, 3) = 460`. In the source this is the sum of the cycle of
differences `71, 81, 91, 1, 11, …, 61` of the base-`10` comma sequence from `997 = 1 · 10³ - 3`,
which is not proved here.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Section 3.1 and display (3). -/
public theorem commaCycleSum_ten_one_three : commaCycleSum 10 1 3 = 460 := by
  decide

/-- The comma map `(d, u, k) → (d', u', k')` as a relation: starting from `d b^k - u`, the comma
sequence reaches `d' b^{k'} - u'`, the final value of the next danger interval
`[d' b^{k'} - b², d' b^{k'})` (final: terminal, or its successor is at least `d' b^{k'}`), where
`(d', k') = (d + 1, k)` if `d < b - 1` and `(1, k + 1)` otherwise.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Section 3.3. -/
public def commaIntervalStep (b d u k u' : ℕ) : Prop :=
  let top := if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)
  0 < u' ∧ u' ≤ b ^ 2 ∧ Relation.ReflTransGen (IsCommaSucc b) (d * b ^ k - u) (top - u') ∧
    (IsCommaTerminal b (top - u') ∨ ∀ m, IsCommaSucc b (top - u') m → top ≤ m)

/-- Characteristic property: a comma-map image `u'` satisfies `0 < u' ≤ b²`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Section 3.3. -/
public theorem commaIntervalStep_bounds {b d u k u' : ℕ} (h : commaIntervalStep b d u k u') :
    0 < u' ∧ u' ≤ b ^ 2 :=
  ⟨h.1, h.2.1⟩

/-- The edge relation of the finite digraph `G_b'`. Vertices are `(d, u, κ)` with `1 ≤ d < b`,
`u ∈ U(b, d)` and `κ < L(b)`, where `L(b)` is the lcm, over `1 ≤ d < b` and
`u ∈ U(b, d) ∪ {0}`, of the eventual period `l(d, u)` of `k ↦ b^k mod ∑ S_b(d, u)`; there is an
edge `(d, u, κ) → (d', u', κ')` when `d'` and `κ'` are the next digit and residue and
`(d, u, k) → (d', u', k')` is a comma-map step for all sufficiently large `k ≡ κ (mod L(b))`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
display (5) and the definition of `G_b'` in Section 3.4. -/
public def commaReducedGraphEdge (b : ℕ) (v w : ℕ × ℕ × ℕ) : Prop :=
  let l : ℕ → ℕ → ℕ := fun d u => sInf {p | 0 < p ∧ ∃ k₀, ∀ k ≥ k₀,
    b ^ k % commaCycleSum b d u = b ^ (k + p) % commaCycleSum b d u}
  let L : ℕ :=
    ((Finset.Ico 1 b).sigma fun d => insert 0 (commaDangerFinalSet b d)).lcm fun p => l p.1 p.2
  let valid : ℕ × ℕ × ℕ → Prop := fun x =>
    1 ≤ x.1 ∧ x.1 < b ∧ x.2.1 ∈ commaDangerFinalSet b x.1 ∧ x.2.2 < L
  valid v ∧ valid w ∧ w.1 = (if v.1 < b - 1 then v.1 + 1 else 1) ∧
    w.2.2 = (if v.1 < b - 1 then v.2.2 else (v.2.2 + 1) % L) ∧
    ∃ K, ∀ k ≥ K, k % L = v.2.2 → commaIntervalStep b v.1 v.2.1 k w.2.1

/-- Characteristic property: an edge of `G_b'` leaves a vertex `(d, u, κ)` with `1 ≤ d < b` and
`u ∈ U(b, d)`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5, Section 3.4. -/
public theorem commaReducedGraphEdge_source {b : ℕ} {v w : ℕ × ℕ × ℕ}
    (h : commaReducedGraphEdge b v w) :
    1 ≤ v.1 ∧ v.1 < b ∧ v.2.1 ∈ commaDangerFinalSet b v.1 :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

end

/-- **Comma interval steps by reachability and the cutoff.** A step `commaIntervalStep b d u k v`
holds iff `0 < v ≤ b²`, the comma sequence from `d b^k - u` reaches `top - v` (possibly in zero
steps), and every comma successor of `top - v` is at least `top`. Here `top = (d + 1) b^k`
if `d < b - 1`, and `top = b^(k + 1)` otherwise. Subtraction is in `ℕ`. The successor
condition holds vacuously in the terminal case. -/
public theorem commaIntervalStep_iff {b d u k v : ℕ} :
    commaIntervalStep b d u k v ↔
      let top := if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)
      0 < v ∧ v ≤ b ^ 2 ∧ Relation.ReflTransGen (IsCommaSucc b) (d * b ^ k - u) (top - v) ∧
        ∀ m, IsCommaSucc b (top - v) m → top ≤ m := by
  constructor
  · rintro ⟨hv, hb, hpath, hterm | hcross⟩
    · exact ⟨hv, hb, hpath, fun _ h => (h.not_isCommaTerminal hterm).elim⟩
    · exact ⟨hv, hb, hpath, hcross⟩
  · rintro ⟨hv, hb, hpath, hcross⟩
    exact ⟨hv, hb, hpath, Or.inr hcross⟩

-- In base two the two differences in every cycle are 1 and 3, including at offset zero.
private theorem binary_cycle_sum {u : ℕ} (hu : u = 0 ∨ u = 1 ∨ u = 3) :
    commaCycleSum 2 1 u = 4 := by
  rw [commaCycleSum_eq_sum_residues_mul_add]
  rcases hu with rfl | rfl | rfl <;> decide

-- Each relevant power sequence is eventually zero modulo 4, hence has period one.
private theorem binary_period (u : ℕ) (hu : u = 0 ∨ u = 1 ∨ u = 3) :
    sInf {p : ℕ | 0 < p ∧ ∃ k₀, ∀ k ≥ k₀,
      2 ^ k % commaCycleSum 2 1 u = 2 ^ (k + p) % commaCycleSum 2 1 u} = 1 := by
  rw [binary_cycle_sum hu]
  let S := {p : ℕ | 0 < p ∧ ∃ k₀, ∀ k ≥ k₀, 2 ^ k % 4 = 2 ^ (k + p) % 4}
  change sInf S = 1
  have hzero (k : ℕ) (hk : 2 ≤ k) : (2 : ℕ) ^ k % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hk)
  have hOne : 1 ∈ S :=
    ⟨by decide, 2, fun k hk => (hzero k hk).trans (hzero (k + 1) (by omega)).symm⟩
  exact le_antisymm (Nat.sInf_le hOne) (Nat.sInf_mem ⟨1, hOne⟩).1

/-- **Edges in the reduced binary comma graph.** The only possible vertices have leading digit
`1`, final offset `1` or `3`, and phase `0`. An edge between such vertices is exactly an interval
step for all sufficiently large exponents, with no residue restriction. -/
public theorem commaReducedGraphEdge_two_iff {v w : ℕ × ℕ × ℕ} :
    commaReducedGraphEdge 2 v w ↔
      v.1 = 1 ∧ w.1 = 1 ∧ (v.2.1 = 1 ∨ v.2.1 = 3) ∧ (w.2.1 = 1 ∨ w.2.1 = 3) ∧
      v.2.2 = 0 ∧ w.2.2 = 0 ∧ ∃ K, ∀ k ≥ K, commaIntervalStep 2 1 v.2.1 k w.2.1 := by
  have hU : commaDangerFinalSet 2 1 = {1, 3} := by decide
  let l : ℕ → ℕ → ℕ := fun d u => sInf {p | 0 < p ∧ ∃ k₀, ∀ k ≥ k₀,
    2 ^ k % commaCycleSum 2 d u = 2 ^ (k + p) % commaCycleSum 2 d u}
  let S := ((Finset.Ico 1 2).sigma fun d => insert 0 (commaDangerFinalSet 2 d))
  have eq_period : S.lcm (fun p => l p.1 p.2) = 1 := by
    calc
      _ = S.lcm (fun _ => 1) := by
        apply Finset.lcm_congr rfl
        intro p hp
        obtain ⟨hd, hu⟩ := Finset.mem_sigma.mp hp
        have hd1 : p.1 = 1 := by
          have := Finset.mem_Ico.mp hd
          omega
        rw [hd1, hU] at hu
        rw [hd1]
        exact binary_period _ (by simpa using hu)
      _ = _ := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ih]
  let L := S.lcm fun p => l p.1 p.2
  change ((1 ≤ v.1 ∧ v.1 < 2 ∧ v.2.1 ∈ commaDangerFinalSet 2 v.1 ∧ v.2.2 < L) ∧
      (1 ≤ w.1 ∧ w.1 < 2 ∧ w.2.1 ∈ commaDangerFinalSet 2 w.1 ∧ w.2.2 < L) ∧
      w.1 = (if v.1 < 1 then v.1 + 1 else 1) ∧
      w.2.2 = (if v.1 < 1 then v.2.2 else (v.2.2 + 1) % L) ∧
      ∃ K, ∀ k ≥ K, k % L = v.2.2 → commaIntervalStep 2 v.1 v.2.1 k w.2.1) ↔ _
  have hL : L = 1 := eq_period
  simp only [hL, Nat.lt_one_iff, Nat.mod_one]
  constructor
  · rintro ⟨⟨hd, hd', hu, hκ⟩, ⟨he, he', hv, hρ⟩, -, -, K, hK⟩
    have hd1 : v.1 = 1 := by omega
    have he1 : w.1 = 1 := by omega
    refine ⟨hd1, he1, ?_, ?_, hκ, hρ, K, ?_⟩
    · simpa [hd1, hU] using hu
    · simpa [he1, hU] using hv
    · simpa only [hd1, hκ, true_implies] using hK
  · rintro ⟨hd, he, hu, hv, hκ, hρ, K, hK⟩
    refine ⟨⟨by omega, by omega, ?_, hκ⟩, ⟨by omega, by omega, ?_, hρ⟩, ?_, ?_, K, ?_⟩
    · simpa [hd, hU] using hu
    · simpa [he, hU] using hv
    · simp [hd, he]
    · simp [hd, hρ]
    · simpa only [hd, hκ, true_implies] using hK

section

open Function Relation

private theorem commaSucc_rightUnique (b : ℕ) : Relator.RightUnique (IsCommaSucc b) := by
  intro n m m' h h'
  obtain ⟨y, hy, rfl⟩ := isCommaSucc_iff_isLeast.mp h
  obtain ⟨z, hz, rfl⟩ := isCommaSucc_iff_isLeast.mp h'
  rw [hy.unique hz]

private theorem commaSucc_le {b x y : ℕ} (h : IsCommaSucc b x y) : x ≤ y := by
  obtain ⟨z, -, rfl⟩ := isCommaSucc_iff_isLeast.mp h
  omega

/-- **Comma paths do not decrease.** Along any finite path of comma successors, the starting
value is at most the ending value. -/
public theorem le_of_comma_path {b x y : ℕ} (h : ReflTransGen (IsCommaSucc b) x y) : x ≤ y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (commaSucc_le hstep)

private theorem commaPath_pos {b x y : ℕ} (hx : 0 < x)
    (h : ReflTransGen (IsCommaSucc b) x y) :
    ReflTransGen (fun a c => 0 < a ∧ IsCommaSucc b a c) x y := by
  induction h with
  | refl => exact .refl
  | tail h hstep ih => exact ih.tail ⟨hx.trans_le (le_of_comma_path h), hstep⟩

-- Reverse the positive part of the relation, where the parent formula applies.
private theorem comparable_of_commaPath_to {b x y z : ℕ} (hb : 2 ≤ b) (hx : 0 < x)
    (hy : 0 < y) (h : ReflTransGen (IsCommaSucc b) x z)
    (h' : ReflTransGen (IsCommaSucc b) y z) :
    ReflTransGen (IsCommaSucc b) x y ∨ ReflTransGen (IsCommaSucc b) y x := by
  let r (a c : ℕ) := 0 < a ∧ IsCommaSucc b a c
  have huniq : Relator.RightUnique (swap r) := by
    intro w a c ha hc
    obtain ⟨i, hi, heq⟩ := isCommaSucc_iff_isLeast.mp ha.2
    obtain ⟨j, hj, heq'⟩ := isCommaSucc_iff_isLeast.mp hc.2
    have hp := (commaChild_parent_eq b w hb).1 a ha.1 ⟨i, hi.1, heq⟩
    have hp' := (commaChild_parent_eq b w hb).1 c hc.1 ⟨j, hj.1, heq'⟩
    exact_mod_cast hp.trans hp'.symm
  have hab : ReflTransGen (swap r) z x := reflTransGen_swap.mpr (commaPath_pos hx h)
  have hac : ReflTransGen (swap r) z y := reflTransGen_swap.mpr (commaPath_pos hy h')
  have forget : r ≤ IsCommaSucc b := fun _ _ hh => hh.2
  rcases hab.total_of_right_unique huniq hac with hxy | hyx
  · exact Or.inr (ReflTransGen.mono forget _ _ (reflTransGen_swap.mp hxy))
  · exact Or.inl (ReflTransGen.mono forget _ _ (reflTransGen_swap.mp hyx))

private theorem eq_of_commaPath_of_final {b top x y : ℕ}
    (hx : IsCommaTerminal b x ∨ ∀ m, IsCommaSucc b x m → top ≤ m)
    (hy : y < top) (h : ReflTransGen (IsCommaSucc b) x y) : x = y := by
  rcases h.cases_head with heq | ⟨m, hxm, hmy⟩
  · exact heq
  · rcases hx with ht | htop
    · exact (hxm.not_isCommaTerminal ht).elim
    · exact ((htop _ hxm).not_gt (lt_of_le_of_lt (le_of_comma_path hmy) hy)).elim

private theorem exists_common_lift {L κ K K' : ℕ} (hκ : κ < L) :
    ∃ k ≥ K, K' ≤ k ∧ 2 < k ∧ k % L = κ := by
  let k := κ + (max K K' + 3) * L
  have hk : max K K' + 3 ≤ k :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (Nat.le_add_left _ _)
  exact ⟨k, by omega, by omega, by omega, by simp [k, Nat.mod_eq_of_lt hκ]⟩

private theorem sq_lt_cutoff {b d k : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hk : 2 < k) :
    b ^ 2 < d * b ^ k :=
  (Nat.pow_lt_pow_right (by omega) hk).trans_le
    (by simpa using Nat.mul_le_mul_right (b ^ k) hd)

private theorem next_digit_injective {b d e : ℕ} (hd1 : 1 ≤ d) (hdb : d < b)
    (he1 : 1 ≤ e) (heb : e < b)
    (h : (if d < b - 1 then d + 1 else 1) = (if e < b - 1 then e + 1 else 1)) : d = e := by
  split_ifs at h <;> omega

private theorem next_phase_injective {L κ κ' : ℕ} (hκ : κ < L) (hκ' : κ' < L)
    (h : (κ + 1) % L = (κ' + 1) % L) : κ = κ' :=
  (Nat.ModEq.add_right_cancel' 1 h).eq_of_lt_of_lt hκ hκ'

private theorem commaReducedGraphEdge_rightUnique {b : ℕ} (hb : 2 ≤ b) :
    Relator.RightUnique (commaReducedGraphEdge b) := by
  rintro ⟨d, u, κ⟩ ⟨e, v, ρ⟩ ⟨e', v', ρ'⟩ h h'
  obtain ⟨hd, -, he, hρ, K, hK⟩ := h
  obtain ⟨-, -, he', hρ', K', hK'⟩ := h'
  obtain ⟨k, hk, hk', hlarge, hres⟩ := exists_common_lift (K := K) (K' := K') hd.2.2.2
  obtain ⟨hv, hvb, hpath, hfinal⟩ := commaIntervalStep_iff.mp (hK k hk hres)
  obtain ⟨hv', hvb', hpath', hfinal'⟩ := commaIntervalStep_iff.mp (hK' k hk' hres)
  change 0 < v at hv
  change v ≤ b ^ 2 at hvb
  change 0 < v' at hv'
  change v' ≤ b ^ 2 at hvb'
  let top := if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)
  have htop : b ^ 2 < top := by
    dsimp only [top]
    split
    · exact sq_lt_cutoff hb (by omega) hlarge
    · simpa only [one_mul] using sq_lt_cutoff (d := 1) hb (by decide) (by omega : 2 < k + 1)
  have hlt : top - v < top := by omega
  have hlt' : top - v' < top := by omega
  have heq : top - v = top - v' := by
    rcases hpath.total_of_right_unique (commaSucc_rightUnique b) hpath' with hh | hh
    · exact eq_of_commaPath_of_final (Or.inr hfinal) hlt' hh
    · exact (eq_of_commaPath_of_final (Or.inr hfinal') hlt hh).symm
  have huv : v = v' := by omega
  exact Prod.ext (he.trans he'.symm) (Prod.ext huv (hρ.trans hρ'.symm))

private theorem commaReducedGraphEdge_leftUnique {b : ℕ} (hb : 2 ≤ b) :
    Relator.LeftUnique (commaReducedGraphEdge b) := by
  rintro ⟨d, u, κ⟩ ⟨e, v, ρ⟩ ⟨t, w, σ⟩ h h'
  obtain ⟨hd, -, ht, hσ, K, hK⟩ := h
  obtain ⟨he, -, ht', hσ', K', hK'⟩ := h'
  have hde : d = e := next_digit_injective hd.1 hd.2.1 he.1 he.2.1 (ht.symm.trans ht')
  subst e
  have hphase : κ = ρ := by
    have hrot := hσ.symm.trans hσ'
    by_cases hlt : d < b - 1
    · simpa only [ite_eq_left hlt] using hrot
    · simp only [ite_eq_right hlt] at hrot
      exact next_phase_injective hd.2.2.2 he.2.2.2 hrot
  subst ρ
  obtain ⟨k, hk, hk', hlarge, hres⟩ := exists_common_lift (K := K) (K' := K') hd.2.2.2
  obtain ⟨-, -, hpath, -⟩ := hK k hk hres
  obtain ⟨-, -, hpath', -⟩ := hK' k hk' hres
  obtain ⟨hu, hub, hfinal⟩ :=
    (commaDanger_final_iff_mem b d k u hb hd.1 hd.2.1 hlarge).mpr hd.2.2.1
  obtain ⟨hv, hvb, hfinal'⟩ :=
    (commaDanger_final_iff_mem b d k v hb hd.1 hd.2.1 hlarge).mpr he.2.2.1
  have htop : b ^ 2 < d * b ^ k := sq_lt_cutoff hb hd.1 hlarge
  have hlt : d * b ^ k - u < d * b ^ k := by omega
  have hlt' : d * b ^ k - v < d * b ^ k := by omega
  change ReflTransGen (IsCommaSucc b) (d * b ^ k - u) _ at hpath
  change ReflTransGen (IsCommaSucc b) (d * b ^ k - v) _ at hpath'
  have heq : d * b ^ k - u = d * b ^ k - v := by
    rcases comparable_of_commaPath_to hb (by omega) (by omega) hpath hpath' with hh | hh
    · exact eq_of_commaPath_of_final hfinal hlt' hh
    · exact (eq_of_commaPath_of_final hfinal' hlt hh).symm
  have huv : u = v := by omega
  exact Prod.ext rfl (Prod.ext huv rfl)

/-- For `b ≥ 2`, `G_b'` has in- and out-degree at most `1`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Lemma 10 (`jis-2025-25.5.5-lem-10`). -/
public theorem commaReducedGraphEdge_degree_le_one (b : ℕ) (hb : 2 ≤ b) :
    (∀ v w w', commaReducedGraphEdge b v w → commaReducedGraphEdge b v w' → w = w') ∧
      ∀ v v' w, commaReducedGraphEdge b v w → commaReducedGraphEdge b v' w → v = v' := by
  exact ⟨fun _ _ _ h h' => commaReducedGraphEdge_rightUnique hb h h',
    fun _ _ _ h h' => commaReducedGraphEdge_leftUnique hb h h'⟩

end

end MetaMathlibExt
