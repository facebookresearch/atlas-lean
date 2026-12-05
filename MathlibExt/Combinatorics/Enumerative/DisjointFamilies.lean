/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Families of disjoint blocks of prescribed sizes

For a finite set `X` and a finite set `I` of block sizes, `Finset.disjointFamilies X I` is the
finite set of the families of pairwise disjoint subsets of `X` (blocks) whose sizes lie in `I`, and
`Finset.blockType I F` records the number `x_j` of blocks of each size `j ∈ I` of a family `F`.

When `0 ∉ I` and `∑_j j x_j ≤ |X|`, the families of a given type `x` number
`|X|! / (∏_{j ∈ I} (j!)^{x_j} x_j! · (|X| - ∑_j j x_j)!)` (`card_disjointFamiliesOfType_mul`,
`card_disjointFamiliesOfType_eq`). When moreover `1 ∉ I`, completing such a family by singletons
gives exactly the set partitions of `X` with `x_j` blocks of each size `j ∈ I` and
`|X| - ∑_j j x_j` singletons, so this is the number of set partitions of that type. Mathlib's
`Multiset.bell` gives the number of set partitions with prescribed block sizes by a formula, with
the product identity `Multiset.bell_mul_eq`, and leaves the counting statement to be proved. The
proof double counts the families with a chosen block of size `j`
(`card_disjointFamiliesOfType_mul_eq_sum`). A sum over the families of a function of their number
of blocks and of their total size is then a sum over the types
(`sum_disjointFamilies_eq_sum_blockType`), and the families of one block are counted by binomial
coefficients (`sum_disjointFamilies_card_eq_one`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed. (version of 15 July 2011,
  https://math.mit.edu/~rstan/ec/ec1.pdf), equation (3.36): the number of set partitions of a
  given type.
-/

open scoped Nat

namespace Finset

variable {γ : Type*} [DecidableEq γ] {I : Finset ℕ}

/-- **Families of disjoint blocks with sizes in a given set.** For a finite set $X$ and a finite
set $I$ of natural numbers, the finite set of the families of pairwise disjoint subsets of $X$
(blocks) each of whose sizes lies in $I$. -/
noncomputable def disjointFamilies (X : Finset γ) (I : Finset ℕ) : Finset (Finset (Finset γ)) := by
  classical
  exact X.powerset.powerset.filter fun F =>
    (∀ S ∈ F, #S ∈ I) ∧ ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T

/-- **Block type of a family.** For a finite set $I$ of natural numbers and a family $F$ of finite
sets, the block type of $F$ records, for each $j \in I$, the number $x_j$ of members of $F$ with
$j$ elements. -/
def blockType (I : Finset ℕ) (F : Finset (Finset γ)) : I → ℕ :=
  fun j => #(F.filter (#· = (j : ℕ)))

/-- **Families of disjoint blocks of a given type.** For a finite set $X$, a finite set $I$ of
natural numbers and $x : I \to \mathbb{N}$, the finite set of the families of pairwise disjoint
subsets of $X$ with exactly $x_j$ blocks of size $j$ for each $j \in I$, and no other blocks. -/
noncomputable def disjointFamiliesOfType (X : Finset γ) (I : Finset ℕ) (x : I → ℕ) :
    Finset (Finset (Finset γ)) := by
  classical
  exact (disjointFamilies X I).filter fun F => blockType I F = x

/-- **Membership in the families of disjoint blocks.** A family $F$ of finite sets belongs to the
families of disjoint blocks of $X$ with sizes in $I$ if and only if every member of $F$ is a
subset of $X$ with a number of elements in $I$, and any two distinct members of $F$ are
disjoint. -/
theorem mem_disjointFamilies {X : Finset γ} {F : Finset (Finset γ)} :
    F ∈ disjointFamilies X I ↔ (∀ S ∈ F, S ⊆ X) ∧ (∀ S ∈ F, #S ∈ I) ∧
      ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T := by
  classical
  simp only [disjointFamilies, mem_filter, mem_powerset]
  constructor
  · rintro ⟨hF, h⟩
    exact ⟨fun S hS => mem_powerset.1 (hF hS), h⟩
  · rintro ⟨hF, h⟩
    exact ⟨fun S hS => mem_powerset.2 (hF S hS), h⟩

/-- **Membership in the families of a given type.** A family $F$ belongs to the families of
disjoint blocks of $X$ of type $x$ if and only if it is a family of disjoint blocks of $X$ with
sizes in $I$ whose block type is $x$. -/
theorem mem_disjointFamiliesOfType {X : Finset γ} {x : I → ℕ} {F : Finset (Finset γ)} :
    F ∈ disjointFamiliesOfType X I x ↔ F ∈ disjointFamilies X I ∧ blockType I F = x := by
  classical
  simp [disjointFamiliesOfType]

omit [DecidableEq γ] in
private theorem sum_update_add {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ → ℕ)
    (x : ι → ℕ) (i : ι) (v : ℕ) :
    ∑ j, g j (Function.update x i v j) + g i (x i) = ∑ j, g j (x j) + g i v := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => g j (x j)) (mem_univ i),
    Function.update_self]
  have : ∑ j ∈ univ.erase i, g j (Function.update x i v j) = ∑ j ∈ univ.erase i, g j (x j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  ring

omit [DecidableEq γ] in
private theorem prod_update_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℕ → ℕ)
    (x : ι → ℕ) (i : ι) (v : ℕ) :
    (∏ j, g j (Function.update x i v j)) * g i (x i) = (∏ j, g j (x j)) * g i v := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => g j (x j)) (mem_univ i),
    Function.update_self]
  have : ∏ j ∈ univ.erase i, g j (Function.update x i v j) = ∏ j ∈ univ.erase i, g j (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [this]
  ring

/-- **Double counting the families of a given type.** Let $X$ be a finite set, $I$ a finite set
of positive integers, $x : I \to \mathbb{N}$ and $j \in I$ with $x_j \ne 0$, and write $D(Y, y)$ for
the number of families of disjoint blocks of a finite set $Y$ of type $y$. Then
$$D(X, x) \cdot x_j = \sum_{S \subseteq X,\ |S| = j} D(X \setminus S, x - e_j),$$
where $x - e_j$ has one block of size $j$ fewer than $x$: both sides count the families of type $x$
with one of their blocks of size $j$ chosen. -/
theorem card_disjointFamiliesOfType_mul_eq_sum (hI : 0 ∉ I) (X : Finset γ) (x : I → ℕ)
    (j₀ : I) (h : x j₀ ≠ 0) :
    #(disjointFamiliesOfType X I x) * x j₀ =
      ∑ S ∈ X.powersetCard j₀,
        #(disjointFamiliesOfType (X \ S) I (Function.update x j₀ (x j₀ - 1))) := by
  have hj₀ : (j₀ : ℕ) ≠ 0 := fun h0 => hI (h0 ▸ j₀.2)
  have hL : #(disjointFamiliesOfType X I x) * x j₀ =
      #((disjointFamiliesOfType X I x).sigma fun F => F.filter (#· = (j₀ : ℕ))) := by
    rw [card_sigma, sum_const_nat]
    intro F hF
    exact congrFun (mem_disjointFamiliesOfType.1 hF).2 j₀
  rw [hL, ← card_sigma]
  refine card_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun q => ⟨insert q.1 q.2, q.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨F, S⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp ⊢
    obtain ⟨hF, hS⟩ := hp
    obtain ⟨hSF, hSc⟩ := mem_filter.1 hS
    obtain ⟨⟨hFX, hFs, hFd⟩, hFt⟩ :=
      (mem_disjointFamiliesOfType.1 hF).imp_left mem_disjointFamilies.1
    refine ⟨mem_powersetCard.2 ⟨hFX S hSF, hSc⟩, mem_disjointFamiliesOfType.2
      ⟨mem_disjointFamilies.2 ⟨fun T hT => ?_, fun T hT => hFs T (mem_of_mem_erase hT),
        fun T hT U hU => hFd T (mem_of_mem_erase hT) U (mem_of_mem_erase hU)⟩, funext fun j => ?_⟩⟩
    · obtain ⟨hTS, hTF⟩ := mem_erase.1 hT
      exact subset_sdiff.2 ⟨hFX T hTF, (hFd S hSF T hTF (Ne.symm hTS)).symm⟩
    · rw [blockType, filter_erase]
      by_cases hj : j = j₀
      · subst hj
        rw [card_erase_of_mem hS, ← hFt, Function.update_self]
        rfl
      · have hSj : S ∉ F.filter (#· = (j : ℕ)) := by
          rw [mem_filter, hSc]
          exact fun h' => hj (Subtype.ext h'.2.symm)
        rw [erase_eq_of_notMem hSj, ← hFt, Function.update_of_ne hj]
        rfl
  · rintro ⟨S, F'⟩ hq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hq ⊢
    obtain ⟨hS, hF'⟩ := hq
    obtain ⟨hSX, hSc⟩ := mem_powersetCard.1 hS
    obtain ⟨⟨hFX, hFs, hFd⟩, hFt⟩ :=
      (mem_disjointFamiliesOfType.1 hF').imp_left mem_disjointFamilies.1
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hSF : S ∉ F' := by
      intro hSF
      obtain ⟨a, ha⟩ := hSne
      exact (mem_sdiff.1 (hFX S hSF ha)).2 ha
    have hdisj : ∀ T ∈ F', Disjoint S T := fun T hT =>
      disjoint_left.2 fun a haS haT => (mem_sdiff.1 (hFX T hT haT)).2 haS
    refine ⟨mem_disjointFamiliesOfType.2 ⟨mem_disjointFamilies.2 ⟨fun T hT => ?_, fun T hT => ?_,
      fun T hT U hU hTU => ?_⟩, funext fun j => ?_⟩, mem_filter.2 ⟨mem_insert_self S F', hSc⟩⟩
    · rcases mem_insert.1 hT with rfl | hT
      · exact hSX
      · exact (hFX T hT).trans sdiff_subset
    · rcases mem_insert.1 hT with rfl | hT
      · rw [hSc]
        exact j₀.2
      · exact hFs T hT
    · rcases mem_insert.1 hT with hTS | hT' <;> rcases mem_insert.1 hU with hUS | hU'
      · exact absurd (hTS.trans hUS.symm) hTU
      · rw [hTS]
        exact hdisj U hU'
      · rw [hUS]
        exact (hdisj T hT').symm
      · exact hFd T hT' U hU' hTU
    · have hFj := congrFun hFt j
      rw [blockType] at hFj ⊢
      rw [filter_insert]
      by_cases hj : j = j₀
      · subst hj
        simp only [hSc, ↓reduceIte]
        rw [card_insert_of_notMem fun h' => hSF (mem_filter.1 h').1, hFj, Function.update_self]
        omega
      · have hSj : ¬ #S = (j : ℕ) := fun h' => hj (Subtype.ext (h'.symm.trans hSc))
        simp only [hSj, ↓reduceIte]
        rw [hFj, Function.update_of_ne hj]
  · rintro ⟨F, S⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hp
    simp [insert_erase (mem_filter.1 hp.2).1]
  · rintro ⟨S, F'⟩ hq
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hq
    obtain ⟨hS, hF'⟩ := hq
    obtain ⟨hSX, hSc⟩ := mem_powersetCard.1 hS
    have hSne : S.Nonempty := card_pos.1 (by omega)
    have hSF : S ∉ F' := by
      intro hSF
      obtain ⟨a, ha⟩ := hSne
      exact (mem_sdiff.1 ((mem_disjointFamilies.1 (mem_disjointFamiliesOfType.1 hF').1).1 S hSF
        ha)).2 ha
    simp [erase_insert hSF]

/-- **The number of families of disjoint blocks of a given type, product form.** Let $X$ be a
finite set, $I$ a finite set of positive integers and $x : I \to \mathbb{N}$ with
$\sum_{j \in I} j x_j \le |X|$. Then the number $D$ of families of pairwise disjoint subsets of $X$
with exactly $x_j$ blocks of size $j$ for each $j \in I$, and no other blocks, satisfies
$$D \cdot \prod_{j \in I} (j!)^{x_j} x_j! \cdot \Bigl(|X| - \sum_{j \in I} j x_j\Bigr)! = |X|!.$$ -/
theorem card_disjointFamiliesOfType_mul (hI : 0 ∉ I) (X : Finset γ) (x : I → ℕ)
    (hx : ∑ j : I, (j : ℕ) * x j ≤ #X) :
    #(disjointFamiliesOfType X I x) * (∏ j : I, ((j : ℕ)! ^ x j * (x j)!)) *
      (#X - ∑ j : I, (j : ℕ) * x j)! = (#X)! := by
  obtain ⟨N, hN⟩ : ∃ N, ∑ j, x j = N := ⟨_, rfl⟩
  induction N generalizing X x with
  | zero =>
    have hx0 : ∀ j, x j = 0 := fun j => (sum_eq_zero_iff.1 hN) j (mem_univ j)
    have hfam : disjointFamiliesOfType X I x = {∅} := by
      ext F
      rw [mem_disjointFamiliesOfType, mem_disjointFamilies, mem_singleton]
      constructor
      · rintro ⟨⟨-, hFs, -⟩, hFt⟩
        refine eq_empty_of_forall_notMem fun S hS => ?_
        have hSj := congrFun hFt ⟨#S, hFs S hS⟩
        rw [hx0, blockType, card_eq_zero] at hSj
        exact notMem_empty S (hSj ▸ mem_filter.2 ⟨hS, rfl⟩)
      · rintro rfl
        exact ⟨⟨by simp, by simp, by simp⟩, funext fun j => by simp [blockType, hx0]⟩
    simp [hfam, hx0]
  | succ N ih =>
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hN
    set x' := Function.update x j₀ (x j₀ - 1) with hx'
    -- the sums and products of the type after removing one block of size `j₀`
    have hsum : ∑ j, x' j = N := by
      have := sum_update_add (fun _ v => v) x j₀ (x j₀ - 1)
      rw [← hx'] at this
      omega
    have hW : ∑ j : I, (j : ℕ) * x' j + (j₀ : ℕ) = ∑ j : I, (j : ℕ) * x j := by
      have := sum_update_add (fun (j : I) v => (j : ℕ) * v) x j₀ (x j₀ - 1)
      rw [← hx'] at this
      have h1 : (j₀ : ℕ) * x j₀ = (j₀ : ℕ) * (x j₀ - 1) + j₀ := by
        rw [← Nat.mul_add_one]
        congr 1
        omega
      omega
    have hP : (∏ j : I, ((j : ℕ)! ^ x j * (x j)!)) =
        (∏ j : I, ((j : ℕ)! ^ x' j * (x' j)!)) * ((j₀ : ℕ)! * x j₀) := by
      have h := prod_update_mul (fun (j : I) v => (j : ℕ)! ^ v * v !) x j₀ (x j₀ - 1)
      rw [← hx'] at h
      have hsplit : (j₀ : ℕ)! ^ x j₀ * (x j₀)! =
          ((j₀ : ℕ)! ^ (x j₀ - 1) * (x j₀ - 1)!) * ((j₀ : ℕ)! * x j₀) := by
        obtain ⟨a, ha⟩ : ∃ a, x j₀ = a + 1 := ⟨x j₀ - 1, by omega⟩
        rw [ha, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
        ring
      have hpos : 0 < (j₀ : ℕ)! ^ (x j₀ - 1) * (x j₀ - 1)! := by positivity
      rw [hsplit, ← mul_assoc, mul_right_comm] at h
      exact (Nat.eq_of_mul_eq_mul_right hpos h).symm
    have hj₀X : (j₀ : ℕ) ≤ #X := by omega
    -- the double counting, with the induction hypothesis on each smaller family
    have hdc := card_disjointFamiliesOfType_mul_eq_sum hI X x j₀ hj₀
    have hS : ∀ S ∈ X.powersetCard j₀,
        #(disjointFamiliesOfType (X \ S) I x') * (∏ j : I, ((j : ℕ)! ^ x' j * (x' j)!)) *
          (#X - ∑ j : I, (j : ℕ) * x j)! = (#X - j₀)! := by
      intro S hS
      obtain ⟨hSX, hSc⟩ := mem_powersetCard.1 hS
      have hcard : #(X \ S) = #X - j₀ := by rw [card_sdiff_of_subset hSX, hSc]
      have := ih (X \ S) x' (by rw [hcard]; omega) hsum
      rw [hcard] at this
      rw [← this]
      congr 2
      omega
    calc #(disjointFamiliesOfType X I x) * (∏ j : I, ((j : ℕ)! ^ x j * (x j)!)) *
          (#X - ∑ j : I, (j : ℕ) * x j)!
        = (#(disjointFamiliesOfType X I x) * x j₀) * (∏ j : I, ((j : ℕ)! ^ x' j * (x' j)!)) *
            (#X - ∑ j : I, (j : ℕ) * x j)! * (j₀ : ℕ)! := by rw [hP]; ring
      _ = (∑ S ∈ X.powersetCard j₀, #(disjointFamiliesOfType (X \ S) I x') *
            (∏ j : I, ((j : ℕ)! ^ x' j * (x' j)!)) *
              (#X - ∑ j : I, (j : ℕ) * x j)!) * (j₀ : ℕ)! := by
          rw [hdc, sum_mul, sum_mul]
      _ = (#X).choose j₀ * (#X - j₀)! * (j₀ : ℕ)! := by
          rw [sum_congr rfl hS, sum_const, card_powersetCard, smul_eq_mul]
      _ = (#X)! := by
          rw [mul_assoc, mul_comm ((#X - j₀)!), ← mul_assoc]
          exact Nat.choose_mul_factorial_mul_factorial hj₀X

/-- **The number of families of disjoint blocks of a given type.** Let $X$ be a finite set, $I$ a
finite set of positive integers and $x : I \to \mathbb{N}$ with $\sum_{j \in I} j x_j \le |X|$.
The number of families of pairwise disjoint subsets of $X$ with exactly $x_j$ blocks of size $j$
for each $j \in I$, and no other blocks, is
$$\frac{|X|!}{\prod_{j \in I} (j!)^{x_j} x_j! \cdot \bigl(|X| - \sum_{j \in I} j x_j\bigr)!},$$
with the division of natural numbers (it is exact by `card_disjointFamiliesOfType_mul`). -/
theorem card_disjointFamiliesOfType_eq (hI : 0 ∉ I) (X : Finset γ) (x : I → ℕ)
    (hx : ∑ j : I, (j : ℕ) * x j ≤ #X) :
    #(disjointFamiliesOfType X I x) =
      (#X)! / ((∏ j : I, ((j : ℕ)! ^ x j * (x j)!)) * (#X - ∑ j : I, (j : ℕ) * x j)!) := by
  have h := card_disjointFamiliesOfType_mul hI X x hx
  rw [mul_assoc] at h
  have hpos : 0 < (∏ j : I, ((j : ℕ)! ^ x j * (x j)!)) * (#X - ∑ j : I, (j : ℕ) * x j)! :=
    Nat.pos_of_ne_zero (mul_ne_zero (prod_ne_zero_iff.2 fun j _ =>
      mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _))
  rw [← h, Nat.mul_div_cancel _ hpos]

/-- **Grouping families of disjoint blocks by their type.** Let $X$ be a finite set, $I$ a finite
set of positive integers, $M$ an additive commutative monoid and
$h : \mathbb{N} \to \mathbb{N} \to M$. The sum, over the families $F$ of disjoint blocks of $X$
with sizes in $I$, of $h$ at the number of blocks of $F$ and their total size is the sum, over the
types $x : I \to \mathbb{N}$ with $\sum_{j \in I} j x_j \le |X|$, of the number of families of
type $x$ times $h\bigl(\sum_j x_j, \sum_j j x_j\bigr)$. -/
theorem sum_disjointFamilies_eq_sum_blockType {M : Type*} [AddCommMonoid M] (hI : 0 ∉ I)
    (X : Finset γ) (h : ℕ → ℕ → M) :
    ∑ F ∈ disjointFamilies X I, h #F (∑ S ∈ F, #S) =
      ∑ x ∈ (Fintype.piFinset fun _ : I => range (#X + 1)) with ∑ j : I, (j : ℕ) * x j ≤ #X,
        #(disjointFamiliesOfType X I x) • h (∑ j, x j) (∑ j : I, (j : ℕ) * x j) := by
  classical
  have hsizes : ∀ F ∈ disjointFamilies X I, ∀ S ∈ F, #S ∈ I := fun F hF S hS =>
    (mem_disjointFamilies.1 hF).2.1 S hS
  have hcard : ∀ F ∈ disjointFamilies X I, #F = ∑ j, blockType I F j := by
    intro F hF
    rw [card_eq_sum_card_fiberwise (hsizes F hF), ← sum_coe_sort]
    rfl
  have hsize : ∀ F ∈ disjointFamilies X I,
      ∑ S ∈ F, #S = ∑ j : I, (j : ℕ) * blockType I F j := by
    intro F hF
    rw [← sum_fiberwise_of_maps_to (hsizes F hF), ← sum_coe_sort]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const_nat fun S hS => (mem_filter.1 hS).2, mul_comm]
    rfl
  have hbound : ∀ F ∈ disjointFamilies X I, ∑ S ∈ F, #S ≤ #X := by
    intro F hF
    obtain ⟨hFX, -, hFd⟩ := mem_disjointFamilies.1 hF
    have hpd : (F : Set (Finset γ)).PairwiseDisjoint id := fun S hS T hT hST =>
      hFd S hS T hT hST
    calc ∑ S ∈ F, #S = #(F.biUnion id) := (card_biUnion hpd).symm
      _ ≤ #X := card_le_card (biUnion_subset.2 fun S hS => hFX S hS)
  have hmaps : ∀ F ∈ disjointFamilies X I,
      blockType I F ∈ (Fintype.piFinset fun _ : I => range (#X + 1)).filter fun x =>
        ∑ j : I, (j : ℕ) * x j ≤ #X := by
    intro F hF
    have hFle : #F ≤ ∑ S ∈ F, #S := by
      rw [card_eq_sum_ones]
      refine sum_le_sum fun T hT => ?_
      have hT0 : #T ≠ 0 := fun h0 => hI (h0 ▸ hsizes F hF T hT)
      omega
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, ?_⟩
    · have := card_filter_le F (#· = (j : ℕ))
      have := hbound F hF
      change #(F.filter (#· = (j : ℕ))) < #X + 1
      omega
    · rw [← hsize F hF]
      exact hbound F hF
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun x _ => ?_
  have hfib : (disjointFamilies X I).filter (blockType I · = x) = disjointFamiliesOfType X I x := by
    ext F
    rw [mem_filter, mem_disjointFamiliesOfType]
  rw [sum_congr rfl fun F hF => by
    rw [hcard F (mem_filter.1 hF).1, hsize F (mem_filter.1 hF).1, (mem_filter.1 hF).2],
    sum_const, hfib]

/-- **Families of one block.** Let $X$ be a finite set, $I$ a finite set of natural numbers, $M$ an
additive commutative monoid and $h : \mathbb{N} \to M$. The sum, over the families of disjoint
blocks of $X$ with sizes in $I$ that have exactly one block, of $h$ at the size of the block is
$\sum_{i \in I,\ i \le |X|} \binom{|X|}{i} h(i)$. -/
theorem sum_disjointFamilies_card_eq_one {M : Type*} [AddCommMonoid M] (X : Finset γ)
    (h : ℕ → M) :
    ∑ F ∈ disjointFamilies X I, (if #F = 1 then h (∑ S ∈ F, #S) else 0) =
      ∑ i ∈ (range (#X + 1)).filter (· ∈ I), (#X).choose i • h i := by
  classical
  rw [← sum_filter]
  have hfilter : (disjointFamilies X I).filter (#· = 1) =
      (X.powerset.filter fun S => #S ∈ I).map ⟨fun S => {S}, singleton_injective⟩ := by
    ext F
    simp only [mem_filter, mem_map, mem_powerset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hF, h1⟩
      obtain ⟨S, rfl⟩ := card_eq_one.1 h1
      obtain ⟨hFX, hFs, -⟩ := mem_disjointFamilies.1 hF
      exact ⟨S, ⟨hFX S (mem_singleton_self S), hFs S (mem_singleton_self S)⟩, rfl⟩
    · rintro ⟨S, ⟨hSX, hS⟩, rfl⟩
      refine ⟨mem_disjointFamilies.2 ⟨fun T hT => ?_, fun T hT => ?_, fun T hT U hU hTU => ?_⟩,
        card_singleton S⟩
      · rw [mem_singleton.1 hT]
        exact hSX
      · rw [mem_singleton.1 hT]
        exact hS
      · exact absurd ((mem_singleton.1 hT).trans (mem_singleton.1 hU).symm) hTU
  rw [hfilter, sum_map]
  simp only [Function.Embedding.coeFn_mk, sum_singleton]
  rw [sum_filter, sum_powerset_apply_card (fun m => if m ∈ I then h m else 0)]
  have hite : ∀ m, (#X).choose m • (if m ∈ I then h m else 0) =
      if m ∈ I then (#X).choose m • h m else 0 := by
    intro m
    split_ifs <;> simp
  simp_rw [hite]
  rw [← sum_filter]

end Finset
