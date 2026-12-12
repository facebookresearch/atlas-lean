/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Horizon-optimal uniform sampling from fair bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, uniform random coins, pp. 17–18; §2.3.1, Computational Problem 2.23, p. 24. Vadhan uses
unbiased independent bits as an algorithmic resource. The variable-length reservoir for a
non-dyadic uniform law and its exact prefix bound are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FairBitRecyclingHorizons
open Finset

/-- **Recycling ledger.** For an alphabet of size $m$, start with one live empty prefix.
At each fair bit, double the live pool; a complete block of $m$ indices returns one index
per output and the leftover indices remain live. The first component below counts prefixes
resolved to each individual label at that depth, the second those still live. Width one
can be resolved without drawing any bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, uniform random coins, pp. 17–18; §2.3.1, Computational Problem 2.23, p. 24. Vadhan uses
independent unbiased bits for algorithms. This prefix ledger for a uniform finite output is
defined here. -/
def ledger (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1/m,1%m)
  | k+1 => let (a,r) := ledger m k; (2*a+(2*r)/m,(2*r)%m)

/-- **One binary refinement.** Given $r<m$ live indices, appending a fresh bit yields
$2r$ equiprobable live children. If $2r≥m$, label its initial $m$ indices by their own
values, once each; otherwise no label is released. In both cases the remaining indices
number exactly $2r$ modulo $m$. This describes the actual allocation behind the recursion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, uniform random coins, pp. 17–18; §2.3.1, Computational Problem 2.23, p. 24. The source
does not give this non-dyadic uniform sampler. The cardinalities of a refinement step are
verified here. -/
theorem refinement (m r : ℕ) (lt : r < m) :
    let stop := fun j ↦ m ≤ 2*r ∧ j<m
    (∀ y < m, #{j ∈ range (2*r) | stop j ∧ j=y} = (2*r)/m) ∧
      #{j ∈ range (2*r) | ¬stop j} = (2*r)%m := by
  intro stop; by_cases e : 2*r<m
  · simp [stop,not_le_of_gt e,Nat.div_eq_of_lt e,Nat.mod_eq_of_lt e]
  · have md : (2*r)%m=2*r-m := by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have dv : (2*r)/m=1 := by apply Nat.div_eq_of_lt_le <;> omega
    have tail : (range (2*r)).filter (fun j ↦ ¬stop j) = range (2*r) \ range m := by
      ext j; simp [stop,le_of_not_gt e]
    constructor
    · intro y hy; have single : (range (2*r)).filter (fun j ↦ stop j ∧ j=y) = {y} := by
        ext j; simp [stop,le_of_not_gt e]; omega
      rw [single,card_singleton,dv]
    · rw [tail,card_sdiff_of_subset (range_mono (le_of_not_gt e)),card_range,card_range,md]

/-- **Simultaneously optimal unresolved prefix counts.** With $m>0$ equally likely
outputs, after $k$ fair bits recycling resolves $\lfloor 2^k/m\rfloor$ prefixes per label
and leaves exactly $2^k$ modulo $m$ unresolved. For any exact sampler, the prefixes already
committed to each label can carry no more than its final probability $1/m$; the resulting
integer bounds force at least this many live prefixes. Thus the same procedure attains the
best stopping probability at every horizon, not merely a separately optimized depth.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, uniform random coins, pp. 17–18; §2.3.1, Computational Problem 2.23, p. 24. The text
treats uniform bits as primitive. This exact stopping-tail certificate for arbitrary finite
alphabet size is derived here. -/
theorem horizons (m : ℕ) (pos : 0 < m) (k : ℕ) :
    ledger m k = (2^k/m,2^k%m) ∧
      ∀ (c : Fin m → ℕ) (live : ℕ), (∀ y, m*c y ≤ 2^k) → (∑ y,c y)+live=2^k →
        (ledger m k).2 ≤ live := by
  have inv (n : ℕ) : m*(ledger m n).1+(ledger m n).2=2^n ∧ (ledger m n).2<m := by
    induction n with
    | zero => exact ⟨Nat.div_add_mod 1 m,Nat.mod_lt _ pos⟩
    | succ n ih =>
      simp only [ledger]
      have eq := Nat.div_add_mod (2*(ledger m n).2) m
      constructor
      · rw [pow_succ]; nlinarith [ih.1]
      · exact Nat.mod_lt _ pos
  have id := inv k; let a := (ledger m k).1; let r := (ledger m k).2
  have q : (2^k)/m=a := by apply Nat.div_eq_of_lt_le <;> dsimp [a] <;> nlinarith [id.1,id.2]
  have rem : (2^k)%m=r := by
    have eq := Nat.div_add_mod (2^k) m; rw [q] at eq; dsimp [a] at eq; dsimp [r]; omega
  constructor
  · apply Prod.ext <;> simp [q,rem,a,r]
  · intro c live caps count
    have le y : c y ≤ a := by
      rw [← q]; exact (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact caps y)
    have sum := sum_le_sum (s := univ) (fun y _ ↦ le y)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    change (∑ y,c y) ≤ m*(ledger m k).1 at sum; omega

end MathlibExt.Probability.FairBitRecyclingHorizons
