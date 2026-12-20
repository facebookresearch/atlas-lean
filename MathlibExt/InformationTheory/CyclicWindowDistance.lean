/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

/-!
# Distance of cyclic window reads

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140; §5.2.4, Equation (5.5), p. 147, with
Construction 5.21, p. 145. Vadhan defines symbolwise Hamming distance, proves a distance
guarantee for field evaluations, and uses cyclic window reads of evaluation words. The sharp
expansion law for window disagreements is derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CyclicWindowDistance
open Finset Function
variable {I A : Type*} [DecidableEq I]

/-- **Window disagreement endpoints.** For a permutation $\sigma$ of the coordinates and a
finite set $S$, `spread σ 0 S = S` and `spread σ (n + 1) S` is the union of
`spread σ n S` with its image under $\sigma$. The parameter counts additional symbols, so zero
means a single-symbol read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Equation (5.5), p. 147, with Construction 5.21, p. 145 (cyclic window reads). This
iterated-union form is defined here. -/
def spread (σ : Equiv.Perm I) : ℕ → Finset I → Finset I
  | 0,S => S
  | n+1,S => let T := spread σ n S; T ∪ T.image σ

/-- **Exact endpoint test.** An endpoint belongs to the window disagreement set if and only
if a mismatching coordinate reaches it in at most the specified number of successor steps:
$j$ lies in `spread σ r S` exactly when $\sigma^k(i) = j$ for some $i \in S$ and some $k \le r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140. The endpoint characterization for
consecutive-symbol reads is derived here from ordinary disagreement sets. -/
theorem endpoint (σ : Equiv.Perm I) (r : ℕ) (S : Finset I) (j : I) :
    j ∈ spread σ r S ↔ ∃ i ∈ S, ∃ k ≤ r, (σ^[k]) i = j := by
  induction r generalizing j with
  | zero => simp [spread]
  | succ r ih =>
    simp only [spread,mem_union,mem_image]; constructor
    · rintro (h | ⟨x,h,e⟩)
      · obtain ⟨i,hi,k,hk,eq⟩ := (ih _).mp h; exact ⟨i,hi,k,by omega,eq⟩
      · obtain ⟨i,hi,k,hk,eq⟩ := (ih _).mp h
        exact ⟨i,hi,k+1,by omega,by rw [iterate_succ_apply',eq,e]⟩
    · rintro ⟨i,hi,k,hk,eq⟩; cases k with
      | zero => exact Or.inl ((ih _).mpr ⟨i,hi,0,Nat.zero_le _,eq⟩)
      | succ k =>
        exact Or.inr ⟨_,(ih _).mpr ⟨i,hi,k,by omega,rfl⟩,by simpa [iterate_succ_apply'] using eq⟩

/-- **Window disagreement grows until saturation.** Suppose the finite coordinate permutation
is one cycle: from any coordinate, iterating its successor reaches every other coordinate. With
$N$ the number of coordinates, a nonempty set $S$ of size $d$ then has
`spread σ r S` of size at least $\min(N,d+r)$. This includes lengths exceeding the cycle size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140. The source's distance is ordinary
Hamming distance, for example in Proposition 5.15. The cyclic read bound is proved here. -/
theorem growth [Fintype I] (σ : Equiv.Perm I) (reach : ∀ i j, ∃ k, (σ^[k]) i = j)
    (S : Finset I) (hs : S.Nonempty) (r : ℕ) :
    min (Fintype.card I) (#S+r) ≤ #(spread σ r S) := by
  have step (T : Finset I) (ht : T.Nonempty) :
      T = univ ∨ T ⊂ T ∪ T.image σ := by
    by_cases eq : T=univ
    · exact Or.inl eq
    · right; apply ssubset_iff_subset_ne.mpr; refine ⟨subset_union_left,?_⟩; intro same
      have closed (i : I) (hi : i ∈ T) : σ i ∈ T := by
        rw [same]; exact mem_union_right _ (mem_image_of_mem _ hi)
      obtain ⟨i,hi⟩ := ht; apply eq; apply eq_univ_of_forall; intro j
      obtain ⟨k,rfl⟩ := reach i j; induction k with
      | zero => exact hi
      | succ k ih => rw [iterate_succ_apply']; exact closed _ ih
  have sub (n : ℕ) : S ⊆ spread σ n S := fun i hi ↦ (endpoint ..).mpr ⟨i,hi,0,Nat.zero_le _,rfl⟩
  induction r with
  | zero => simp [spread]
  | succ r ih =>
    obtain eq | lt := step _ (hs.mono (sub r))
    · simp [spread,eq]
    · have c := card_lt_card lt; change _ ≤ #(_ ∪ _) ; omega

/-- **Consecutive errors attain the bound.** Start at one coordinate of a finite single
cycle, mark a run extending through $k$ successors, then read windows of length $r+1$. With $N$
the number of coordinates, the number of disagreeing endpoints is exactly $\min(N,k+r+1)$.
This witnesses sharpness at all run and window lengths, including wraparound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140. The textbook proves symbol-distance
estimates, not this sharpness statement for consecutive errors. The run argument is local. -/
theorem run [Fintype I] (σ : Equiv.Perm I) (reach : ∀ i j, ∃ k, (σ^[k]) i = j)
    (i : I) (k r : ℕ) : #(spread σ r (spread σ k {i})) = min (Fintype.card I) (k+r+1) := by
  have semigroup (a b : ℕ) (S : Finset I) : spread σ b (spread σ a S) = spread σ (a+b) S := by
    induction b with
    | zero => rfl
    | succ b ih => change spread σ b (spread σ a S) ∪ _ = spread σ (a+b) S ∪ _
                   rw [ih]; rfl
  rw [semigroup]; apply le_antisymm
  · apply le_min (card_le_univ _)
    have eq : spread σ (k+r) {i} = (range (k+r+1)).image (fun j ↦ (σ^[j]) i) := by
      ext x; simp only [endpoint,mem_singleton,exists_eq_left,mem_image,mem_range]; grind
    rw [eq]; exact card_image_le.trans_eq (card_range _)
  · have g := growth σ reach {i} (singleton_nonempty i) (k+r); simpa [Nat.add_comm 1] using g

/-- **Cyclic window read.** For a permutation $\sigma$ of the coordinates, a number $r$ and a
word $x$, the windowed word `window σ r x` assigns to each coordinate $j$ the block of $r+1$
symbols whose entry $k$ is $x(\sigma^{-(r-k)}(j))$, for $k = 0, \dots, r$: the window of
consecutive symbols along $\sigma$ that ends at $j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Equation (5.5), p. 147, with Construction 5.21, p. 145. This endpoint-indexed form is
defined here. -/
def window (σ : Equiv.Perm I) (r : ℕ) (x : I → A) (j : I) : Fin (r + 1) → A :=
  fun k ↦ x ((σ.symm)^[r - k] j)

/-- **Window disagreements are the spread of symbol disagreements.** On a finite set of
coordinates, the windowed words `window σ r x` and `window σ r y` differ at coordinate $j$
exactly when $j$ lies in `spread σ r S`, where $S$ is the set of coordinates at which $x$ and
$y$ differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Equation (5.5), p. 147 (windowed symbols). The identity is proved here. -/
theorem window_disagree [Fintype I] [DecidableEq A] (σ : Equiv.Perm I) (r : ℕ) (x y : I → A) :
    ({j | window σ r x j ≠ window σ r y j} : Finset I) = spread σ r {i | x i ≠ y i} := by
  ext j
  simp only [mem_filter, mem_univ, true_and, endpoint, window, ne_eq, funext_iff, not_forall]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hk, r - k, Nat.sub_le _ _, (σ.rightInverse_symm.iterate (r - k)) j⟩
  · rintro ⟨i, hi, m, hm, rfl⟩
    refine ⟨⟨r - m, by omega⟩, ?_⟩
    have e : r - (r - m) = m := by omega
    simp only [e]; rwa [(σ.leftInverse_symm.iterate m) i]

omit [DecidableEq I] in
/-- **Window distance of two words.** Let the finite coordinate permutation be one cycle and
let $N$ be the number of coordinates. For distinct words $x$ and $y$ over any alphabet with
decidable equality, differing in $d$ coordinates, the windowed words `window σ r x` and
`window σ r y` differ in at least $\min(N, d + r)$ coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; Proposition 5.15, p. 140; §5.2.4, Equation (5.5), p. 147
(windowed symbols). The bound itself is proved here. -/
theorem words [Fintype I] [DecidableEq A] (σ : Equiv.Perm I) (reach : ∀ i j, ∃ k, (σ^[k]) i = j)
    (x y : I → A) (hne : x ≠ y) (r : ℕ) :
    min (Fintype.card I) (#{i | x i ≠ y i} + r) ≤ #{j | window σ r x j ≠ window σ r y j} := by
  classical
  rw [window_disagree]; apply growth σ reach
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne; exact ⟨j, by simp [hj]⟩

end MathlibExt.InformationTheory.CyclicWindowDistance
