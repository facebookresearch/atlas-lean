/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

/-!
# Length histograms for variable-length exact extraction from uniform tickets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1 and the biased-source example, pp. 167–169. Vadhan defines deterministic
extractors with a fixed output size. This module instead studies length histograms, the counts
of tickets assigned to each word of each length, for a variable output length with exact
fairness at each attained length. No declaration here shows that every such extractor has a
histogram; the statements concern histograms only.
-/

@[expose] public section
namespace MathlibExt.Probability.DyadicTicketOutputTails
open Finset

/-- **Tickets represented by a flat length histogram.** Entry $c_i$ is the number of
tickets assigned to each individual bit string of length $i$. Counting all strings at that
length costs $2^ic_i$ tickets. Recursing on the tail doubles the cost because each longer
string has two possible first bits. Read as an extractor, such a histogram gives exact
uniformity conditional on length, not independence between the length and a preselected
infinite bit stream; the statements below concern histograms only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1 and the biased-source example, pp. 167–169. The source defines extraction
toward a fixed-size uniform target. The accounting here is for variable lengths and exact
conditional fairness. -/
def mass : List ℕ → ℕ
  | [] => 0
  | c::cs => c+2*mass cs

/-- **Dyadic packing up to a length cap.** Retain an odd leftover ticket at the current
length, pair the rest to supply a fair bit and recurse. At the cap all remaining tickets
are used. In particular powers of two need no shorter output until the cap is reached.

Source: P. Elias, *The efficient construction of an unbiased random sequence*, Ann. Math.
Statist. 43(3), 865–870, 1972 (not read; unverified), packs $N$ equally likely outcomes by
the binary expansion of $N$: the $2^j$ words of length $j$ are used exactly when the binary
digit of $N$ at position $j$ is one. The chapter notes of Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.5, p. 209, point to it. This definition caps that packing at length $L$. -/
def pack : ℕ → ℕ → List ℕ
  | 0,N => [N]
  | L+1,N => N%2 :: pack L (N/2)

/-- **All tail bounds are sharp together.** For a histogram $c$ with $\sum_i 2^ic_i=N$, the
tail mass $\sum_{i\ge j}2^ic_i$ (the tickets assigned to words of length at least $j$) is a
multiple of $2^j$ no greater than $N$, hence at most $2^j\lfloor N/2^j\rfloor$. The packing
with length cap $L$ has total mass $N$ and $L+1$ entries, and attains equality at each
$j\le L$, not just at a single chosen threshold. These are statements about histograms; no
declaration here shows that every fair variable-length extractor has such a histogram.

Source: the packing is Elias's binary-expansion construction, credited at `pack`
(not read; unverified). Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published
December 2012 version, §6.1.1, Definition 6.1, pp. 167–169, defines extractors with a fixed
output size and states no such bound. The tail bounds for length histograms and their
simultaneous attainment by the capped packing are proved here. -/
theorem tails (N L : ℕ) : mass (pack L N)=N ∧ (pack L N).length=L+1 ∧
    (∀ j ≤ L,mass ((pack L N).drop j)=N/2^j) ∧
      ∀ cs : List ℕ,mass cs=N → ∀ j,2^j*mass (cs.drop j) ≤ 2^j*(N/2^j) := by
  have correct (l m : ℕ) : mass (pack l m)=m ∧ (pack l m).length=l+1 := by
    induction l generalizing m with
    | zero => simp [pack,mass]
    | succ l ih => simp only [pack,mass,List.length_cons,(ih _).1,(ih _).2,Nat.mod_add_div,and_self]
  have tailBound (cs : List ℕ) (j : ℕ) : 2^j*mass (cs.drop j) ≤ mass cs := by
    induction j generalizing cs with
    | zero => simp
    | succ j ih => cases cs with
      | nil => simp [mass]
      | cons c cs => simp only [List.drop_succ_cons,mass,pow_succ]; nlinarith [ih cs]
  refine ⟨(correct L N).1,(correct L N).2,?_,?_⟩
  · intro j; induction j generalizing L N with
    | zero => simp [correct]
    | succ j ih => cases L with
      | zero => omega
      | succ L => intro h; simp only [pack,List.drop_succ_cons]
                  rw [ih _ _ (by omega),Nat.div_div_eq_div_mul,pow_succ']
  · intro cs eq j; apply Nat.mul_le_mul_left; apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm,← eq]; exact tailBound cs j

/-- **Every histogram is a deterministic encoder.** On exactly the number of tickets
specified by the histogram, there is a bijection assigning a length, a fixed-width word
index, and a copy number. Dropping the copy number is a deterministic output with equal
multiplicity for every word of the same length. The word index is the ordinary integer
encoding of an $i$-bit string in the range $[0,2^i)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1 and the biased-source example, pp. 167–169. Vadhan defines a deterministic
extraction map. This construction realizes the finite fair histograms used by the tail optimum.
-/
noncomputable def encoder (cs : List ℕ) : Fin (mass cs) ≃
    (Σ i : Fin cs.length,Fin (2^i.val) × Fin (cs.get i)) := by
  apply (Fintype.equivFinOfCardEq _).symm
  rw [Fintype.card_sigma]; simp only [Fintype.card_prod,Fintype.card_fin]
  induction cs with
  | nil => simp [mass]
  | cons c cs ih =>
    change (∑ i : Fin (cs.length+1),2^i.val*(c::cs).get i)=_
    rw [Fin.sum_univ_succ]; simp only [List.get_cons_zero,Fin.val_zero,pow_zero,one_mul,
      Fin.val_succ,pow_succ']; simp_rw [mul_assoc,← mul_sum]
    change c+2*(∑ i : Fin cs.length,2^i.val*cs.get i)=_; rw [ih]; rfl

end MathlibExt.Probability.DyadicTicketOutputTails
