/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deterministic layers for list decoding concatenated codes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133; §5.5, Problem 5.2(2), p. 159. Vadhan asks for the relative radius
(1−ε₁ℓ₂)δ₂ and the list bound ℓ₁ℓ₂. The deterministic layers, multiplicity-sensitive estimate and
finite absolute-threshold proof are supplied here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LayeredInnerListConcatenation
open Finset

variable {I A M : Type*} {k : ℕ}

/-- **Hard word at one layer.** At each position take the entry of its inner list at the
specified index, using a fixed symbol when the list is shorter. Entries need not be distinct.
For lists of length at most $k$, the $k$ layers together contain every listed symbol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for a concatenated list-decoding guarantee. Padding and
deterministic enumeration of layers are specified here. -/
def layer (L : I → List A) (z : A) (j : Fin k) (i : I) : A := ((L i)[j.val]?).getD z

/-- **Agreement count.** On a finite coordinate type, count the coordinates where two hard
words over an alphabet with decidable equality agree. The count is absolute, not normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133, defines agreement as a proportion. Here an integer count is used.
-/
def agree [Fintype I] [DecidableEq A] (x y : I → A) := #{i | x i = y i}

/-- **Number of outer calls returning a message.** Run the ordinary outer list decoder on
each of the $k$ hard words. Count layers that report the message once each, even if two layers
happen to present the same hard word. No statistical independence between calls is involved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, gives a target list-size product. Counting repeated appearances is
a refinement derived here. -/
def votes [DecidableEq M] (D : Fin k → Finset M) (m : M) : ℕ := #{j | m ∈ D j}

private lemma all_hits [Fintype I] [DecidableEq A] (L : I → List A) (bound : ∀ i, (L i).length ≤ k)
    (z : A) (x : I → A) : #{i | x i ∈ L i} ≤ ∑ j : Fin k, agree x (layer L z j) := by
  simp only [agree,card_filter]; rw [sum_comm]; apply sum_le_sum; intro i _
  split_ifs with h
  · obtain ⟨j,hj,w⟩ := List.getElem_of_mem h
    let a : Fin k := ⟨j,hj.trans_le (bound i)⟩
    have yes : x i = layer L z a i := by simp [layer,a,List.getElem?_eq_getElem hj,w]
    have H := single_le_sum (s := (univ : Finset (Fin k)))
      (f := fun j ↦ if x i = layer L z j i then 1 else 0) (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
    simpa only [ite_eq_left yes] using H
  · exact Nat.zero_le _

/-- **Bound the number of inner-list hits by outer multiplicity.** On $N$ finite coordinates,
suppose each list has length at most $k$, and a message omitted by a layer's outer decoder
agrees with its hard word in at most $b$ positions. If $v$ layers return that message, its
inner lists contain its symbols in at most $kb+v(N-b)$ positions. The threshold $b$ is real;
it need not be an integer. Empty inner lists and padding are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for ordinary concatenated list decoding. The
multiplicity-sensitive bound with arbitrary inner lists is proved here. -/
theorem envelope [Fintype I] [DecidableEq A] [DecidableEq M] (L : I → List A)
    (len : ∀ i, (L i).length ≤ k) (z : A) (x : I → A) (m : M) (D : Fin k → Finset M) (b : ℝ)
    (miss : ∀ j, m ∉ D j → (agree x (layer L z j) : ℝ) ≤ b) :
    (#{i | x i ∈ L i} : ℝ) ≤ k*b + votes D m * (Fintype.card I-b) := by
  let N : ℝ := Fintype.card I
  have aux (j : Fin k) : (agree x (layer L z j) : ℝ) ≤ if m ∈ D j then N else b := by
    split_ifs with hj
    · dsimp [agree,N]; exact_mod_cast card_le_univ _
    · exact miss j hj
  have low : (#{i | x i ∈ L i} : ℝ) ≤ ∑ j : Fin k, (agree x (layer L z j) : ℝ) := by
    exact_mod_cast all_hits L len z x
  apply low.trans; apply (sum_le_sum fun j _ ↦ aux j).trans
  have c := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun j ↦ m ∈ D j)
  simp only [card_univ,Fintype.card_fin] at c
  have cr : (votes D m : ℝ) + #{j : Fin k | m ∉ D j} = k := by exact_mod_cast c
  rw [sum_ite]; simp only [sum_const,nsmul_eq_mul]; change _ * N + _ * b ≤ _
  dsimp [N]; rw [← cr]; unfold votes; exact le_of_eq (by ring)

/-- **Multiplicity costs list capacity.** For $k$ finite message lists of size at most $B$ on
a finite message type, at most $kB/t$ messages can occur in at least $t$ layers when $t>0$.
The displayed integer inequality also holds for $t=0$, when it gives no useful bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for the product bound. The repeated-return counting inequality
is proved here. -/
theorem capacity [Fintype M] [DecidableEq M] (D : Fin k → Finset M) (B t : ℕ)
    (bound : ∀ j, (D j).card ≤ B) : t * #{m | t ≤ votes D m} ≤ k*B := by
  have eq : ∑ m, votes D m = ∑ j, (D j).card := by
    simp only [votes,card_filter]; rw [sum_comm]; apply sum_congr rfl; intro j _; simp
  calc
    _ = ∑ m : M, if t ≤ votes D m then t else 0 := by simp [← sum_filter, Nat.mul_comm]
    _ ≤ ∑ m, votes D m := by apply sum_le_sum; intro m _; split_ifs <;> omega
    _ ≤ k*B := by rw [eq]; simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
                       sum_le_sum (s := univ) (fun j _ ↦ bound j)


/-- **Filter a deterministic union of outer lists.** On finitely many blocks and inner
coordinates, evaluate the concatenated word of each candidate. Keep exactly those messages
in the union of all $k$ outer calls whose total unnormalized Hamming error is strictly below
the real cutoff $R$. Filtering requires an equality test on physical symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for the concatenated list bound. This explicit deterministic
set of validated candidates is defined here. -/
noncomputable def result {J P : Type*} [Fintype I] [Fintype J] [DecidableEq P] [DecidableEq M]
    (outer : M → I → A) (inner : A → J → P) (y : I → J → P) (D : Fin k → Finset M) (R : ℝ) :=
  (univ.biUnion D).filter fun m ↦ ((∑ i, #{j | inner (outer m i) j ≠ y i j} : ℕ) : ℝ) < R

/-- **Count blocks whose true symbols occur on the inner lists.** Give each of finitely many
blocks a nonnegative error count. Suppose absence of the true symbol from its list costs at
least $r≥0$ inner errors. If $u$ lists contain the true symbol out of $N$ blocks, the total
error is at least $(N-u)r$. This remains meaningful for nonintegral thresholds and zero hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for a relative-radius guarantee. The explicit counting step is
proved here. -/
theorem block_bound [Fintype I] [DecidableEq A] (x : I → A) (L : I → List A) (err : I → ℕ)
    {r : ℝ} (absent : ∀ i, x i ∉ L i → r ≤ err i) :
    ((Fintype.card I : ℝ) - #{i | x i ∈ L i}) * r ≤ ∑ i, (err i : ℝ) := by
  have eq := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i ↦ x i ∈ L i)
  simp only [card_univ] at eq
  have h : (#{i | x i ∈ L i} : ℝ) + #{i | x i ∉ L i} = Fintype.card I := by exact_mod_cast eq
  calc
    _ = (#{i | x i ∉ L i} : ℝ) * r := by rw [← h]; ring
    _ = ∑ i : I, if x i ∈ L i then 0 else r := by rw [sum_ite]; simp
    _ ≤ _ := by
      apply sum_le_sum; intro i _; split_ifs with hi
      · positivity
      · exact absent i hi

/-- **List decoding a concatenation with ordinary outer calls.** Given finite block and inner
coordinate types and an arbitrary message type, let the outer encoder produce $N$ symbols.
At a given received
word, the inner decoder lists at most $k$ symbols per block and includes every symbol with
fewer than $r>0$ physical errors there. Every ordinary outer call returns at most $B$ messages
and includes each one agreeing on more than $b$ blocks. The $k$ layered calls, followed by
exact validation, give all messages with total physical errors strictly below $(N-kb)r$ and
no others. Their number is at most $kB$. A nonpositive cutoff yields an empty list, not an
implicit assumption of a positive radius. A fallback symbol is supplied for padding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for relative radius $(1-ε_1ℓ_2)δ_2$ and list size $ℓ_1ℓ_2$.
The proof here uses absolute real thresholds and finite deterministic layers with strict
inequalities; no running-time claim is made. -/
theorem concatenate {J P : Type*} [Fintype I] [Fintype J] [DecidableEq M]
    [DecidableEq A] [DecidableEq P] (outer : M → I → A) (inner : A → J → P) (y : I → J → P)
    (L : I → List A) (len : ∀ i, (L i).length ≤ k) (z : A) (decode : (I → A) → Finset M)
    (B : ℕ) (b r : ℝ) (hr : 0 < r) (cap : ∀ w, (decode w).card ≤ B)
    (hout : ∀ w m, b < agree (outer m) w → m ∈ decode w)
    (hin : ∀ i a, (#{j | inner a j ≠ y i j} : ℝ) < r → a ∈ L i) :
    let D := fun j : Fin k ↦ decode (layer L z j)
    let R := ((Fintype.card I : ℝ) - k*b) * r
    let Z := result outer inner y D R
    (∀ m, m ∈ Z ↔ ((∑ i, #{j | inner (outer m i) j ≠ y i j} : ℕ) : ℝ) < R) ∧
      Z.card ≤ k*B := by
  classical
  intro D R Z
  constructor
  · intro m; change m ∈ (univ.biUnion D).filter _ ↔ _; rw [mem_filter]; constructor
    · exact And.right
    · intro e; refine ⟨?_,e⟩; by_contra no
      have none (j : Fin k) : m ∉ D j := fun h ↦ no (mem_biUnion.mpr ⟨j,mem_univ j,h⟩)
      have v : votes D m = 0 := by simp [votes,none]
      have hi := envelope L len z (outer m) m D b
        (fun j h ↦ le_of_not_gt fun H ↦ h (hout _ _ H))
      rw [v, Nat.cast_zero, zero_mul, add_zero] at hi
      have lo := block_bound (outer m) L (fun i ↦ #{j | inner (outer m i) j ≠ y i j})
        (r := r) (fun i h ↦ le_of_not_gt fun H ↦ h (hin i _ H))
      change ((∑ i, #{j | inner (outer m i) j ≠ y i j} : ℕ) : ℝ) <
        ((Fintype.card I : ℝ)-k*b)*r at e
      push_cast at e
      exact (not_lt_of_ge lo) (e.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hi _) hr.le))
  · exact (card_le_card (filter_subset ..)).trans ((card_biUnion_le ..).trans (by
      simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
        sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ ↦ cap (layer L z j))))

/-- **Translate absolute to relative radius.** For $N$ outer positions, $H$ symbols per
inner block and inner list-size cap $k$, scaling the outer agreement fraction $ε$ by $N$
and the inner radius $δ$ by $H$ gives the unnormalized threshold $(1-εk)δNH$. This algebraic
identity does not require positivity of the threshold; interpreting a relative error does
require positive block lengths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.2(2), p. 159, asks for the relative-radius formula; this scaling calculation
connects it to the preceding absolute-budget theorem. -/
theorem scale (N H k : ℕ) (ε δ : ℝ) : ((N:ℝ)-k*(ε*N))*(δ*H) = (1-ε*k)*δ*N*H := by ring

end MathlibExt.InformationTheory.LayeredInnerListConcatenation
