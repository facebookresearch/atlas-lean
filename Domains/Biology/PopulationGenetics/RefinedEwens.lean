/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The refined Ewens sampling formula for several mutation classes

Strahov (2026) considers the infinitely-many-alleles model in which the alleles fall into `k`
classes, a mutation creating a new allele of class `l` at its own rate `θ_l`. The allelic
composition of a sample of `n` genes is then the matrix `(a^{(l)}_j)`, where `a^{(l)}_j` is the
number of alleles of class `l` carried by exactly `j` genes of the sample, or equivalently the
**multiple partition** `Λ = (λ^{(1)}, …, λ^{(k)})` of `n` into `k` components whose component
`λ^{(l)}` has `a^{(l)}_j` parts equal to `j` (`MultiPartition`, Strahov's `𝕐_n^{(k)}`). The
**refined Ewens sampling formula** (Strahov 2026, (1.3) and (2.6)) is

`M(Λ) = n! / (θ)_n · ∏_{l=1}^k ∏_{j=1}^n (θ_l / j) ^ {a^{(l)}_j} / a^{(l)}_j!`,

with `θ = θ_1 + ⋯ + θ_k` and `(θ)_n = θ (θ + 1) ⋯ (θ + n - 1)` (`refinedEwensProb`). For `k = 1`
it is the Ewens sampling formula `ewensProb`.

This file proves the combinatorial properties of the formula that Strahov establishes:

* `coloredHoppeStep_nonneg`, `sum_coloredHoppeStep`, `deleteProb_nonneg`, `sum_deleteProb`: the
  urn of Hoppe with `k` black balls of masses `θ_l` (`coloredHoppeStep`), for `θ_l ≥ 0` and
  `θ + n > 0`, and the removal of a uniformly chosen gene (`deleteProb`, Strahov's (2.11)) are
  transition probabilities: their entries are nonnegative and their rows sum to one;
* `coloredHoppeLaw_eq_refinedEwensProb` (Strahov 2026, Theorem 3.4): the urn generates the
  formula (`coloredHoppeLaw`), an identity for all real `θ_l`, which for `θ_l > 0` says that the
  formula is the law of the allelic composition of the urn after `n` draws;
* `sum_refinedEwensProb_merge_eq` (Strahov 2026, Proposition 5.1): for `θ > 0`, forgetting the
  classes, that is merging the components (`MultiPartition.merge`), gives the Ewens sampling
  formula with parameter `θ`;
* `sum_refinedEwensProb` (Strahov 2026, Proposition 2.1) and `refinedEwensProb_nonneg`: for
  `θ_l ≥ 0` with `θ > 0`, the formula is a probability distribution on the multiple partitions
  of `n`;
* `sum_deleteProb_mul_refinedEwensProb` (Strahov 2026, Proposition 2.3): for `θ + n ≠ 0`,
  deleting a uniformly chosen gene of a sample of `n + 1` genes turns the formula for `n + 1`
  into the formula for `n`, so for `θ_l > 0` the laws for `n = 1, 2, …` form a multiple
  partition structure;
* `sum_refinedEwensProb_count_eq`, `sum_refinedEwensProb_count_eq_zero` (Strahov 2026, (1.3)
  and (2.5)): written on the matrix `(a^{(l)}_j)`, the law is `refinedEwensConfigProb` on the
  matrices with `∑_l ∑_j j a^{(l)}_j = n`, and `0` on the others.

It also defines the allelic composition of a sample whose genes carry labelled alleles
(`MultiPartition.ofLabels`), and the probability `sampleProb x Λ` that `n` independent draws
from given allele frequencies `x` have composition `Λ`.

The proofs go through one identity: removing a uniformly chosen gene and adding one gene by the
urn are dual, `M_{n+1}(Λ) · deleteProb Λ Λ' = M_n(Λ') · coloredHoppeStep θ Λ' Λ`
(`refinedEwensProb_mul_deleteProb`). With the stochasticity of either step it gives the other
step's statement.

## References

* E. Strahov, *A refinement of the Ewens sampling formula*, Adv. in Appl. Math. 175 (2026),
  103043; arXiv:2403.05077v3, whose numbering is used here.
* F. M. Hoppe, *Pólya-like urns and the Ewens sampling formula*, J. Math. Biol. 20 (1984),
  91–94.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat ENNReal

namespace Domains.Biology.PopulationGenetics.RefinedEwens

open MathlibExt.Biology.PopulationGenetics.Ewens

/-! ### Multiple partitions -/

/-- A **multiple partition** of `n` into `k` components (Strahov 2026, §2, the set `𝕐_n^{(k)}`):
a family `Λ = (λ^{(1)}, …, λ^{(k)})` of partitions with `|λ^{(1)}| + ⋯ + |λ^{(k)}| = n`, where
`parts l` is the multiset of the parts of `λ^{(l)}`. It is the allelic composition of a sample of
`n` genes whose alleles fall into `k` classes: `parts l` lists, for each allele of class `l` in
the sample, the number of genes that carry it. -/
@[ext] structure MultiPartition (k n : ℕ) where
  /-- The parts of the `l`-th component: one entry per allele of class `l`, its number of
  copies. -/
  parts : Fin k → Multiset ℕ
  /-- Every part is positive. -/
  parts_pos : ∀ l, ∀ j ∈ parts l, 0 < j
  /-- The parts of all components sum to `n`. -/
  parts_sum : ∑ l, (parts l).sum = n

namespace MultiPartition

variable {k n : ℕ}

instance : DecidableEq (MultiPartition k n) := fun Λ Λ' =>
  decidable_of_iff (Λ.parts = Λ'.parts) MultiPartition.ext_iff.symm

-- Each component has at most `n` boxes.
lemma sum_parts_le (Λ : MultiPartition k n) (l : Fin k) : (Λ.parts l).sum ≤ n :=
  calc (Λ.parts l).sum ≤ ∑ l', (Λ.parts l').sum :=
        single_le_sum (f := fun l' => (Λ.parts l').sum) (fun _ _ => Nat.zero_le _) (mem_univ l)
    _ = n := Λ.parts_sum

-- Every part is at most `n`.
lemma le_of_mem_parts (Λ : MultiPartition k n) {l : Fin k} {j : ℕ} (h : j ∈ Λ.parts l) :
    j ≤ n :=
  (Multiset.le_sum_of_mem h).trans (Λ.sum_parts_le l)

-- No part is zero.
lemma zero_notMem_parts (Λ : MultiPartition k n) (l : Fin k) : 0 ∉ Λ.parts l :=
  fun h => lt_irrefl 0 (Λ.parts_pos l 0 h)

-- The components of a multiple partition of `n`, each as a partition of its size `≤ n`; this
-- encoding gives the `Fintype` instance.
def toSigma (Λ : MultiPartition k n) (l : Fin k) :
    Σ m : Fin (n + 1), (m : ℕ).Partition :=
  ⟨⟨(Λ.parts l).sum, Nat.lt_succ_of_le (Λ.sum_parts_le l)⟩,
    ⟨Λ.parts l, fun h => Λ.parts_pos l _ h, rfl⟩⟩

-- A multiple partition is determined by its components.
lemma toSigma_injective : Function.Injective (toSigma (k := k) (n := n)) := by
  intro Λ Λ' h
  ext1
  funext l
  exact congrArg (fun f => (f l).2.parts) h

instance : Fintype (MultiPartition k n) := Fintype.ofInjective _ toSigma_injective

/-- The entry `a^{(l)}_j` of the allelic composition: the number of parts equal to `j` in the
`l`-th component, that is, the number of alleles of class `l` carried by exactly `j` genes. -/
def count (Λ : MultiPartition k n) (l : Fin k) (j : ℕ) : ℕ := (Λ.parts l).count j

/-- The **union** `λ^{(1)} ∪ ⋯ ∪ λ^{(k)}` of the components (Strahov 2026, §5): the partition of
`n` whose parts are those of all the components, that is, the allelic partition of the sample
when the classes are not distinguished. -/
def merge (Λ : MultiPartition k n) : n.Partition where
  parts := ∑ l, Λ.parts l
  parts_pos := by
    intro j hj
    obtain ⟨l, -, hl⟩ := Multiset.mem_sum.mp hj
    exact Λ.parts_pos l j hl
  parts_sum := by rw [Multiset.sum_sum]; exact Λ.parts_sum

end MultiPartition

open MultiPartition

variable {k n : ℕ}

/-! ### The formula -/

/-- **The refined Ewens sampling formula on allele-count matrices** (Strahov 2026, (1.3)): for
mutation parameters `θ_1, …, θ_k`, `θ = θ_1 + ⋯ + θ_k` and a matrix `a l j = a^{(l)}_j` (the
number of alleles of class `l` carried by exactly `j` genes),

`n! / (θ)_n · ∏_{l=1}^k ∏_{j=1}^n (θ_l / j) ^ {a^{(l)}_j} / a^{(l)}_j!`,

where `(θ)_n = θ (θ + 1) ⋯ (θ + n - 1)` is the rising factorial (`ascPochhammer`). Only the
entries with `1 ≤ j ≤ n` enter. It is defined for all real `θ_l`, with `x / 0 = 0` when
`(θ)_n = 0`. For `θ_l > 0` and `∑_l ∑_{j=1}^n j a^{(l)}_j = n` it is the probability, under the
law `refinedEwensProb θ` on the allelic compositions of `n` genes, that the composition agrees
with `a` at `1, …, n` (`sum_refinedEwensProb_count_eq`); otherwise no composition agrees with `a`
there, although the formula need not vanish. By Strahov (2026, Theorem 1.1) it is the limit law
of the allelic composition of a sample of `n` genes from a stationary Wright–Fisher population
of `2N` genes with mutation probabilities `θ_l / (4N)`, as `N → ∞`. -/
def refinedEwensConfigProb (θ : Fin k → ℝ) (n : ℕ) (a : Fin k → ℕ → ℕ) : ℝ :=
  (n ! : ℝ) / (ascPochhammer ℝ n).eval (∑ l, θ l) *
    ∏ l, ∏ j ∈ Icc 1 n, (θ l / j) ^ a l j / ((a l j)! : ℝ)

/-- **The refined Ewens sampling formula on multiple partitions** (Strahov 2026, (2.6)): the
weight of the allelic composition `Λ` of `n` genes is `refinedEwensConfigProb θ n` at its matrix
`a^{(l)}_j = Λ.count l j`,

`n! / (θ)_n · ∏_{l=1}^k ∏_{j=1}^n (θ_l / j) ^ {a^{(l)}_j} / a^{(l)}_j!`,

with `θ = θ_1 + ⋯ + θ_k`. It is defined for all real `θ_l`. For `k = 1` it is the Ewens sampling
formula with parameter `θ_1`, written on the allele counts `Λ.count 0`; for `θ_l ≥ 0` it is
nonnegative (`refinedEwensProb_nonneg`), and for `θ_1 + ⋯ + θ_k > 0` it sums to one over the
multiple partitions of `n` (`sum_refinedEwensProb`). -/
def refinedEwensProb (θ : Fin k → ℝ) (Λ : MultiPartition k n) : ℝ :=
  refinedEwensConfigProb θ n Λ.count

/-- The weight `∏_j (t / j) ^ {m_j} / m_j!` of one component with parts `m`, where `m_j` is the
number of parts equal to `j`. -/
private def classWeight (t : ℝ) (m : Multiset ℕ) : ℝ :=
  ∏ j ∈ m.toFinset, (t / j) ^ m.count j / ((m.count j)! : ℝ)

/-- The product of the weights of the components. -/
private def weight (θ : Fin k → ℝ) (Λ : MultiPartition k n) : ℝ :=
  ∏ l, classWeight (θ l) (Λ.parts l)

private lemma refinedEwensProb_eq_weight (θ : Fin k → ℝ) (Λ : MultiPartition k n) :
    refinedEwensProb θ Λ = (n ! : ℝ) / (ascPochhammer ℝ n).eval (∑ l, θ l) * weight θ Λ := by
  unfold refinedEwensProb refinedEwensConfigProb weight classWeight
  congr 1
  refine prod_congr rfl fun l _ => (prod_subset (fun j hj => ?_) fun j _ hj => ?_).symm
  · rw [Multiset.mem_toFinset] at hj
    exact mem_Icc.mpr ⟨Λ.parts_pos l j hj, Λ.le_of_mem_parts hj⟩
  · rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hj
    simp [MultiPartition.count, hj]

private lemma classWeight_split (t : ℝ) (s : Multiset ℕ) (a : ℕ) :
    classWeight t s = (t / a) ^ s.count a / (s.count a)! *
      ∏ j ∈ s.toFinset.erase a, (t / j) ^ s.count j / (s.count j)! := by
  classical
  by_cases ha : a ∈ s.toFinset
  · exact (mul_prod_erase _ _ ha).symm
  · have hc : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
    simp [classWeight, hc, erase_eq_of_notMem ha]

private lemma classWeight_cons_split (t : ℝ) (s : Multiset ℕ) (a : ℕ) :
    classWeight t (a ::ₘ s) = (t / a) ^ (s.count a + 1) / (s.count a + 1)! *
      ∏ j ∈ s.toFinset.erase a, (t / j) ^ s.count j / (s.count j)! := by
  classical
  rw [classWeight_split t (a ::ₘ s) a]
  simp only [Multiset.count_cons_self, Multiset.toFinset_cons, erase_insert_eq_erase]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [Multiset.count_cons_of_ne (mem_erase.mp hj).1]

/-- Adding a part `a` multiplies the weight by `t / (a · (number of parts a))`. -/
private lemma classWeight_cons (t : ℝ) (s : Multiset ℕ) {a : ℕ} (ha : a ≠ 0) :
    classWeight t (a ::ₘ s) * (a * (a ::ₘ s).count a : ℝ) = t * classWeight t s := by
  rw [classWeight_cons_split, classWeight_split t s a]
  simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hf : ((s.count a)! : ℝ) ≠ 0 := by positivity
  have hc : (s.count a : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-! ### Adding one gene and removing one gene -/

-- Adding a gene to an allele with `i` copies (`i = 0`: a new allele) adds one to the sum.
private lemma sum_grow {m : Multiset ℕ} {i : ℕ} (hi : i = 0 ∨ i ∈ m) :
    ((i + 1) ::ₘ m.erase i).sum = m.sum + 1 := by
  rw [Multiset.sum_cons]
  rcases hi with rfl | hi
  · by_cases h0 : 0 ∈ m
    · have := Multiset.sum_erase h0
      omega
    · rw [Multiset.erase_of_notMem h0]
      omega
  · have := Multiset.sum_erase hi
    omega

-- The sum of the components after one component is replaced.
private lemma sum_update_parts {m : ℕ} (P : Fin k → Multiset ℕ) (hP : ∑ l, (P l).sum = m)
    (l : Fin k) (x : Multiset ℕ) :
    ∑ l', (Function.update P l x l').sum + (P l).sum = x.sum + m := by
  rw [← hP, Fintype.sum_eq_add_sum_compl l, Function.update_self,
    Fintype.sum_eq_add_sum_compl l (fun l' => (P l').sum)]
  have : ∑ i ∈ {l}ᶜ, (Function.update P l x i).sum = ∑ i ∈ {l}ᶜ, (P i).sum :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (by simpa using hi)]
  rw [this]
  ring

/-- The multiple partition of `n + 1` obtained from `Λ` by one more gene of an allele of class
`l` with `i` copies, which then has `i + 1` copies; for `i = 0` the gene carries a new allele of
class `l`. -/
private def growAt (Λ : MultiPartition k n) (l : Fin k) (i : ℕ) (hi : i = 0 ∨ i ∈ Λ.parts l) :
    MultiPartition k (n + 1) where
  parts := Function.update Λ.parts l ((i + 1) ::ₘ (Λ.parts l).erase i)
  parts_pos := by
    intro l' j hj
    by_cases hl : l' = l
    · subst hl
      rw [Function.update_self] at hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · omega
      · exact Λ.parts_pos l' j (Multiset.mem_of_mem_erase hj)
    · rw [Function.update_of_ne hl] at hj
      exact Λ.parts_pos l' j hj
  parts_sum := by
    have := sum_update_parts Λ.parts Λ.parts_sum l ((i + 1) ::ₘ (Λ.parts l).erase i)
    rw [sum_grow hi] at this
    omega

-- The parts left in a component with parts `M` when one gene of an allele with `i + 1` copies
-- is removed: that allele keeps `i` copies, or disappears if `i = 0`.
private def shrink (i : ℕ) (M : Multiset ℕ) : Multiset ℕ :=
  if i = 0 then M.erase 1 else i ::ₘ M.erase (i + 1)

private lemma sum_shrink {M : Multiset ℕ} {i : ℕ} (hi : i + 1 ∈ M) :
    (shrink i M).sum + 1 = M.sum := by
  have := Multiset.sum_erase hi
  unfold shrink
  split_ifs with h
  · subst h
    simpa [add_comm] using this
  · rw [Multiset.sum_cons]
    omega

/-- The multiple partition of `n` obtained from `Λ` by removing one gene of an allele of
class `l` with `i + 1` copies. -/
private def shrinkAt (Λ : MultiPartition k (n + 1)) (l : Fin k) (i : ℕ) (hi : i + 1 ∈ Λ.parts l) :
    MultiPartition k n where
  parts := Function.update Λ.parts l (shrink i (Λ.parts l))
  parts_pos := by
    intro l' j hj
    by_cases hl : l' = l
    · subst hl
      rw [Function.update_self] at hj
      unfold shrink at hj
      split_ifs at hj with h
      · exact Λ.parts_pos l' j (Multiset.mem_of_mem_erase hj)
      · rcases Multiset.mem_cons.mp hj with rfl | hj
        · omega
        · exact Λ.parts_pos l' j (Multiset.mem_of_mem_erase hj)
    · rw [Function.update_of_ne hl] at hj
      exact Λ.parts_pos l' j hj
  parts_sum := by
    have := sum_update_parts Λ.parts Λ.parts_sum l (shrink i (Λ.parts l))
    have h2 := sum_shrink hi
    omega

-- Removing the gene added by `growAt` gives the multiple partition back.
private lemma shrink_grow {m : Multiset ℕ} (h0 : 0 ∉ m) {i : ℕ} (hi : i = 0 ∨ i ∈ m) :
    shrink i ((i + 1) ::ₘ m.erase i) = m := by
  unfold shrink
  split_ifs with h
  · subst h
    rw [Multiset.erase_cons_head, Multiset.erase_of_notMem h0]
  · rw [Multiset.erase_cons_head, Multiset.cons_erase (hi.resolve_left h)]

-- Adding back a gene to the allele that `shrinkAt` reduced gives the multiple partition back.
private lemma grow_shrink {M : Multiset ℕ} (h0 : 0 ∉ M) {i : ℕ} (hi : i + 1 ∈ M) :
    (i + 1) ::ₘ (shrink i M).erase i = M := by
  unfold shrink
  split_ifs with h
  · subst h
    have : 0 ∉ M.erase 1 := fun h => h0 (Multiset.mem_of_mem_erase h)
    rw [Multiset.erase_of_notMem this, Multiset.cons_erase hi]
  · rw [Multiset.erase_cons_head, Multiset.cons_erase hi]

-- A sum over multiple partitions of a term that vanishes unless the parts are given ones.
private lemma sum_ite_parts_eq {m : ℕ} (Λ₀ : MultiPartition k m) (f : MultiPartition k m → ℝ) :
    ∑ Λ : MultiPartition k m, (if Λ.parts = Λ₀.parts then f Λ else 0) = f Λ₀ := by
  simp_rw [← MultiPartition.ext_iff]
  exact Fintype.sum_ite_eq' Λ₀ f

-- `∑_j j a_j` over the sizes `j` of a component is its number of boxes.
private lemma sum_toFinset_mul_count (m : Multiset ℕ) :
    ∑ j ∈ m.toFinset, (j * m.count j : ℝ) = m.sum := by
  have hs : (∑ j ∈ m.toFinset, m.count j * j) = m.sum := by
    simpa [nsmul_eq_mul] using (Finset.sum_multiset_count m).symm
  exact_mod_cast (by simpa only [Nat.mul_comm] using hs)

/-! ### The urn of Hoppe with `k` black balls, and the removal of one gene -/

/-- One step of the **urn of Hoppe with `k` black balls** (Strahov 2026, §3.4), on allelic
compositions: the urn holds, for each class `l`, a black ball of mass `θ_l` and one ball of mass
`1` per gene of class `l` already drawn, colored by the allele of that gene. A ball is drawn
with probability proportional to its mass. Drawing the black ball of class `l`, with probability
`θ_l / (θ + n)`, where `θ = θ_1 + ⋯ + θ_k`, adds a gene carrying a new allele of class `l`; drawing
a ball of an allele of class `l` with `i` copies, with probability `i / (θ + n)`, adds one more
copy of that allele. The value is the probability of going from the composition `Λ'` of `n`
genes to the composition `Λ` of `n + 1` genes: the sum over the classes `l` and the sizes `i`
(`i = 0` for a new allele) with `Λ` equal to `Λ'` with one part `i` of the `l`-th component
replaced by `i + 1`, of `θ_l / (θ + n)` for `i = 0` and of `i a^{(l)}_i / (θ + n)` for `i ≥ 1`,
where `a^{(l)}_i = Λ'.count l i`. For `θ_l ≥ 0` with `θ + n > 0` it is a transition probability:
its entries are nonnegative (`coloredHoppeStep_nonneg`) and its rows sum to one
(`sum_coloredHoppeStep`). -/
def coloredHoppeStep (θ : Fin k → ℝ) (Λ' : MultiPartition k n) (Λ : MultiPartition k (n + 1)) :
    ℝ :=
  ∑ l, ∑ i ∈ insert 0 (Λ'.parts l).toFinset,
    if Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
      (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n)
    else 0

/-- The law of the allelic composition after `n` draws from the urn of Hoppe with `k` black balls
(`coloredHoppeStep`), started from the empty urn:
`coloredHoppeLaw θ (n + 1) Λ = ∑ Λ', coloredHoppeLaw θ n Λ' * coloredHoppeStep θ Λ' Λ`. For
`θ_l ≥ 0` with `θ_1 + ⋯ + θ_k > 0` it is a probability distribution on the multiple partitions
of `n`, the refined Ewens sampling formula (`coloredHoppeLaw_eq_refinedEwensProb`). -/
def coloredHoppeLaw (θ : Fin k → ℝ) : (n : ℕ) → MultiPartition k n → ℝ
  | 0, _ => 1
  | n + 1, Λ => ∑ Λ' : MultiPartition k n, coloredHoppeLaw θ n Λ' * coloredHoppeStep θ Λ' Λ

/-- **Removal of a uniformly chosen gene** (Strahov 2026, (2.11)): the probability that removing
one of the `n + 1` genes of a sample with allelic composition `Λ`, chosen uniformly, leaves the
composition `Λ'`. The chosen gene belongs to an allele of class `l` with `i + 1` copies with
probability `(i + 1) a^{(l)}_{i+1} / (n + 1)`, where `a^{(l)}_{i+1} = Λ.count l (i + 1)`, and its
removal leaves that allele with `i` copies (removes it for `i = 0`). The value is the sum, over
the classes `l` and the sizes `i` with `Λ` equal to `Λ'` with one part `i` of the `l`-th
component replaced by `i + 1` (`i = 0`: one new part `1`), of `(i + 1) a^{(l)}_{i+1} / (n + 1)`.
It is a transition probability: its entries are nonnegative (`deleteProb_nonneg`) and its rows
sum to one (`sum_deleteProb`). -/
def deleteProb (Λ : MultiPartition k (n + 1)) (Λ' : MultiPartition k n) : ℝ :=
  ∑ l, ∑ i ∈ insert 0 (Λ'.parts l).toFinset,
    if Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
      ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) / (n + 1)
    else 0

/-- The entries `coloredHoppeStep θ Λ' Λ` of the urn of Hoppe with `k` black balls are
nonnegative when every `θ_l ≥ 0`. -/
theorem coloredHoppeStep_nonneg {θ : Fin k → ℝ} (hθ : ∀ l, 0 ≤ θ l) (Λ' : MultiPartition k n)
    (Λ : MultiPartition k (n + 1)) : 0 ≤ coloredHoppeStep θ Λ' Λ := by
  have hd : 0 ≤ ∑ l, θ l + n := add_nonneg (sum_nonneg fun l _ => hθ l) (Nat.cast_nonneg _)
  refine sum_nonneg fun l _ => sum_nonneg fun i _ => ?_
  split_ifs with h hi
  · exact div_nonneg (hθ l) hd
  · exact div_nonneg (by positivity) hd
  · exact le_rfl

/-- The entries `deleteProb Λ Λ'` of the removal of a uniformly chosen gene are nonnegative. -/
theorem deleteProb_nonneg (Λ : MultiPartition k (n + 1)) (Λ' : MultiPartition k n) :
    0 ≤ deleteProb Λ Λ' := by
  refine sum_nonneg fun l _ => sum_nonneg fun i _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

-- The weights of a component before and after one more gene joins an allele with `i` copies.
private lemma classWeight_grow (t : ℝ) {m : Multiset ℕ} (h0 : 0 ∉ m) {i : ℕ}
    (hi : i = 0 ∨ i ∈ m) :
    classWeight t ((i + 1) ::ₘ m.erase i) * (((i + 1 : ℕ) : ℝ) *
        ((i + 1) ::ₘ m.erase i).count (i + 1)) =
      (if i = 0 then t else (i * m.count i : ℝ)) * classWeight t m := by
  have h1 := classWeight_cons t (m.erase i) (a := i + 1) (by omega)
  rw [h1]
  split_ifs with h
  · subst h
    rw [Multiset.erase_of_notMem h0]
  · have hm := hi.resolve_left h
    have h2 := classWeight_cons t (m.erase i) (a := i) h
    rw [Multiset.cons_erase hm] at h2
    rw [← h2]
    ring

-- The weight of `growAt Λ' l i`.
private lemma weight_growAt (θ : Fin k → ℝ) (Λ' : MultiPartition k n) (l : Fin k) (i : ℕ)
    (hi : i = 0 ∨ i ∈ Λ'.parts l) :
    weight θ (growAt Λ' l i hi) * (((i + 1 : ℕ) : ℝ) * (growAt Λ' l i hi).count l (i + 1)) =
      (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) * weight θ Λ' := by
  have hl : l ∈ (univ : Finset (Fin k)) := mem_univ l
  have hW : weight θ (growAt Λ' l i hi) = classWeight (θ l) ((i + 1) ::ₘ (Λ'.parts l).erase i) *
      ∏ l' ∈ univ \ {l}, classWeight (θ l') (Λ'.parts l') := by
    unfold weight growAt
    have := prod_update_of_mem hl (fun l' => classWeight (θ l') (Λ'.parts l'))
      (classWeight (θ l) ((i + 1) ::ₘ (Λ'.parts l).erase i))
    rw [← this]
    refine prod_congr rfl fun l' _ => ?_
    by_cases h : l' = l
    · subst h; simp
    · simp [Function.update_of_ne h]
  have hW' : weight θ Λ' = classWeight (θ l) (Λ'.parts l) *
      ∏ l' ∈ univ \ {l}, classWeight (θ l') (Λ'.parts l') := by
    unfold weight
    rw [← mul_prod_erase univ _ hl, sdiff_singleton_eq_erase]
  have hc : (growAt Λ' l i hi).count l (i + 1) =
      ((i + 1) ::ₘ (Λ'.parts l).erase i).count (i + 1) := by
    simp [MultiPartition.count, growAt]
  rw [hW, hW', hc, MultiPartition.count]
  have := classWeight_grow (θ l) (Λ'.zero_notMem_parts l) hi
  calc _ = (classWeight (θ l) ((i + 1) ::ₘ (Λ'.parts l).erase i) * (((i + 1 : ℕ) : ℝ) *
        ((i + 1) ::ₘ (Λ'.parts l).erase i).count (i + 1))) *
          ∏ l' ∈ univ \ {l}, classWeight (θ l') (Λ'.parts l') := by ring
    _ = _ := by rw [this]; ring

/-- **Duality of the two steps**: removing a uniformly chosen gene from a sample of `n + 1` genes
and adding one gene by the urn of Hoppe with `k` black balls satisfy
`M_{n+1}(Λ) · deleteProb Λ Λ' = M_n(Λ') · coloredHoppeStep θ Λ' Λ`, where `M = refinedEwensProb θ`,
for all real `θ_l`. -/
theorem refinedEwensProb_mul_deleteProb (θ : Fin k → ℝ) (Λ : MultiPartition k (n + 1))
    (Λ' : MultiPartition k n) :
    refinedEwensProb θ Λ * deleteProb Λ Λ' = refinedEwensProb θ Λ' * coloredHoppeStep θ Λ' Λ := by
  unfold deleteProb coloredHoppeStep
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi' => ?_
  have hi : i = 0 ∨ i ∈ Λ'.parts l := by
    rcases mem_insert.mp hi' with h | h
    · exact Or.inl h
    · exact Or.inr (Multiset.mem_toFinset.mp h)
  by_cases h : Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i)
  · rw [ite_eq_left h, ite_eq_left h]
    have hΛ : Λ = growAt Λ' l i hi := MultiPartition.ext h
    subst hΛ
    rw [refinedEwensProb_eq_weight, refinedEwensProb_eq_weight, Nat.factorial_succ,
      ascPochhammer_succ_eval]
    have key := weight_growAt θ Λ' l i hi
    set g : ℝ := if i = 0 then θ l else (i * Λ'.count l i : ℝ)
    set c : ℝ := ((growAt Λ' l i hi).count l (i + 1) : ℝ)
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [div_eq_mul_inv, mul_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key ⊢
    calc _ = (n ! : ℝ) * ((ascPochhammer ℝ n).eval (∑ l, θ l))⁻¹ * (∑ l, θ l + n)⁻¹ *
          (weight θ (growAt Λ' l i hi) * ((i + 1) * c)) * ((n + 1) * (n + 1 : ℝ)⁻¹) := by ring
      _ = _ := by rw [key, mul_inv_cancel₀ hn]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

-- The sizes `i` that `coloredHoppeStep` and `deleteProb` range over in one component.
private lemma mem_insert_zero_toFinset {m : Multiset ℕ} {i : ℕ} :
    i ∈ insert 0 m.toFinset ↔ i = 0 ∨ i ∈ m := by
  rw [mem_insert, Multiset.mem_toFinset]

-- Summing the urn's probabilities over the sizes `i` of one component.
private lemma sum_insert_zero_toFinset (t : ℝ) (m : Multiset ℕ) (h0 : 0 ∉ m) :
    ∑ i ∈ insert 0 m.toFinset, (if i = 0 then t else (i * m.count i : ℝ)) = t + m.sum := by
  have h0' : (0 : ℕ) ∉ m.toFinset := by rwa [Multiset.mem_toFinset]
  rw [sum_insert h0', ite_eq_left rfl, ← sum_toFinset_mul_count]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i ≠ 0 := fun h => h0' (h ▸ hi)
  rw [ite_eq_right this]

/-- **The rows of the urn of Hoppe with `k` black balls sum to one**: for every composition `Λ'`
of `n` genes, `∑_Λ coloredHoppeStep θ Λ' Λ = 1` over the compositions `Λ` of `n + 1` genes,
provided `θ_1 + ⋯ + θ_k + n ≠ 0`. With `coloredHoppeStep_nonneg`, the urn is a Markov chain when
moreover every `θ_l ≥ 0`. -/
theorem sum_coloredHoppeStep (θ : Fin k → ℝ) (hθ : ∑ l, θ l + n ≠ 0) (Λ' : MultiPartition k n) :
    ∑ Λ : MultiPartition k (n + 1), coloredHoppeStep θ Λ' Λ = 1 := by
  unfold coloredHoppeStep
  rw [sum_comm]
  have hl : ∀ l, ∑ Λ : MultiPartition k (n + 1), ∑ i ∈ insert 0 (Λ'.parts l).toFinset,
      (if Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
        (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0) =
      (θ l + (Λ'.parts l).sum) / (∑ l, θ l + n) := by
    intro l
    rw [sum_comm, ← sum_insert_zero_toFinset (θ l) (Λ'.parts l) (Λ'.zero_notMem_parts l),
      sum_div]
    refine sum_congr rfl fun i hi => ?_
    exact sum_ite_parts_eq (growAt Λ' l i (mem_insert_zero_toFinset.mp hi)) _
  rw [sum_congr rfl fun l _ => hl l, ← sum_div, sum_add_distrib]
  have : ∑ l, ((Λ'.parts l).sum : ℝ) = n := by exact_mod_cast Λ'.parts_sum
  rw [this]
  exact div_self hθ

/-- **The refined Ewens sampling formula defines a multiple partition structure** (Strahov 2026,
Proposition 2.3, in the form (2.10)): for `θ = θ_1 + ⋯ + θ_k` with `θ + n ≠ 0`,
`∑_Λ deleteProb Λ Λ' · M_{n+1}(Λ) = M_n(Λ')`, where `M = refinedEwensProb θ` and `deleteProb` is
the removal of a uniformly chosen gene (Strahov's (2.11)). So for `θ_l > 0`, removing a uniformly
chosen gene from a sample of `n + 1` genes whose allelic composition has the law `M_{n+1}` gives
a sample of `n` genes whose composition has the law `M_n`. -/
theorem sum_deleteProb_mul_refinedEwensProb (θ : Fin k → ℝ) (hθ : ∑ l, θ l + n ≠ 0)
    (Λ' : MultiPartition k n) :
    ∑ Λ : MultiPartition k (n + 1), deleteProb Λ Λ' * refinedEwensProb θ Λ =
      refinedEwensProb θ Λ' := by
  simp_rw [mul_comm (deleteProb _ Λ'), refinedEwensProb_mul_deleteProb]
  rw [← mul_sum, sum_coloredHoppeStep θ hθ Λ', mul_one]

-- `∑_{i ≤ n} (i + 1) a_{i+1}` is the number of boxes of a component with parts at most `n + 1`.
private lemma sum_range_succ_mul_count (m : Multiset ℕ) (hm : ∀ j ∈ m, j ≤ n + 1) :
    ∑ i ∈ range (n + 1), ((i + 1 : ℕ) * m.count (i + 1) : ℝ) = m.sum := by
  rw [← sum_toFinset_mul_count]
  have hsub : m.toFinset ⊆ range (n + 2) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (hm j (Multiset.mem_toFinset.mp hj)))
  rw [sum_subset hsub fun j _ hj => by
    rw [Multiset.count_eq_zero.mpr (by simpa using hj)]; simp]
  conv_rhs => rw [sum_range_succ']
  simp

/-- **The rows of the removal of a uniformly chosen gene sum to one**: for every composition `Λ`
of `n + 1` genes, `∑_Λ' deleteProb Λ Λ' = 1` over the compositions `Λ'` of `n` genes. With
`deleteProb_nonneg`, the removal is a transition probability. -/
theorem sum_deleteProb (Λ : MultiPartition k (n + 1)) :
    ∑ Λ' : MultiPartition k n, deleteProb Λ Λ' = 1 := by
  classical
  -- Extend the sum over the sizes `i` of `Λ'` to all `i ≤ n`, then exchange the sums.
  have hext : ∀ (Λ' : MultiPartition k n) (l : Fin k),
      (∑ i ∈ insert 0 (Λ'.parts l).toFinset,
        if Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
          ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) / (n + 1) else 0) =
      ∑ i ∈ range (n + 1), if (i = 0 ∨ i ∈ Λ'.parts l) ∧
          Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
          ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) / (n + 1) else 0 := by
    intro Λ' l
    have hsub : insert 0 (Λ'.parts l).toFinset ⊆ range (n + 1) := by
      refine insert_subset_iff.mpr ⟨mem_range.mpr (Nat.succ_pos n), fun j hj => ?_⟩
      exact mem_range.mpr (Nat.lt_succ_of_le (Λ'.le_of_mem_parts (Multiset.mem_toFinset.mp hj)))
    rw [← inter_eq_right.mpr hsub, ← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    by_cases hv : i = 0 ∨ i ∈ Λ'.parts l
    · have hm : i ∈ insert 0 (Λ'.parts l).toFinset := mem_insert_zero_toFinset.mpr hv
      simp only [hm, hv, true_and, ite_true]
    · have hm : i ∉ insert 0 (Λ'.parts l).toFinset := fun h => hv (mem_insert_zero_toFinset.mp h)
      simp only [hm, hv, false_and, ite_false]
  -- For fixed `l` and `i`, exactly `shrinkAt Λ l i` contributes, if `i + 1` is a part.
  have hone : ∀ (l : Fin k) (i : ℕ),
      (∑ Λ' : MultiPartition k n, if (i = 0 ∨ i ∈ Λ'.parts l) ∧
          Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
          ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) / (n + 1) else 0) =
        ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) / (n + 1) := by
    intro l i
    by_cases hi : i + 1 ∈ Λ.parts l
    · have hiff : ∀ Λ' : MultiPartition k n, ((i = 0 ∨ i ∈ Λ'.parts l) ∧
          Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i)) ↔
          Λ' = shrinkAt Λ l i hi := by
        intro Λ'
        constructor
        · rintro ⟨hv, h⟩
          refine MultiPartition.ext (funext fun l' => ?_)
          change Λ'.parts l' = Function.update Λ.parts l (shrink i (Λ.parts l)) l'
          by_cases hl : l' = l
          · subst hl
            rw [Function.update_self, h, Function.update_self,
              shrink_grow (Λ'.zero_notMem_parts l') hv]
          · rw [Function.update_of_ne hl, h, Function.update_of_ne hl]
        · rintro rfl
          refine ⟨?_, funext fun l' => ?_⟩
          · by_cases h0 : i = 0
            · exact Or.inl h0
            · right
              change i ∈ Function.update Λ.parts l (shrink i (Λ.parts l)) l
              rw [Function.update_self, shrink, ite_eq_right h0]
              exact Multiset.mem_cons_self _ _
          · change Λ.parts l' = Function.update (Function.update Λ.parts l (shrink i (Λ.parts l)))
              l ((i + 1) ::ₘ (Function.update Λ.parts l (shrink i (Λ.parts l)) l).erase i) l'
            by_cases hl : l' = l
            · subst hl
              rw [Function.update_self, Function.update_self,
                grow_shrink (Λ.zero_notMem_parts l') hi]
            · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      simp_rw [hiff]
      exact Fintype.sum_ite_eq' _ _
    · have h0 : Λ.count l (i + 1) = 0 := Multiset.count_eq_zero.mpr hi
      simp [h0]
  unfold deleteProb
  simp_rw [hext]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (MultiPartition k n))) (t := range (n + 1))]
  simp_rw [hone]
  simp_rw [← sum_div]
  have hsum : ∀ l, ∑ i ∈ range (n + 1), ((i + 1 : ℕ) * Λ.count l (i + 1) : ℝ) =
      ((Λ.parts l).sum : ℝ) := fun l =>
    sum_range_succ_mul_count (Λ.parts l) fun j hj => Λ.le_of_mem_parts hj
  simp_rw [hsum]
  have : ∑ l, ((Λ.parts l).sum : ℝ) = n + 1 := by exact_mod_cast Λ.parts_sum
  rw [this, div_self (by positivity)]

/-- **The urn of Hoppe with `k` black balls generates the refined Ewens sampling formula**
(Strahov 2026, Theorem 3.4): `coloredHoppeLaw θ n = refinedEwensProb θ`, for all real `θ_l`.
So, for `θ_l > 0`, the allelic composition of the urn after `n` draws has the law
`refinedEwensProb θ`. -/
theorem coloredHoppeLaw_eq_refinedEwensProb (θ : Fin k → ℝ) (Λ : MultiPartition k n) :
    coloredHoppeLaw θ n Λ = refinedEwensProb θ Λ := by
  induction n with
  | zero =>
    simp [coloredHoppeLaw, refinedEwensProb, refinedEwensConfigProb]
  | succ n ih =>
    change ∑ Λ' : MultiPartition k n, coloredHoppeLaw θ n Λ' * coloredHoppeStep θ Λ' Λ = _
    simp_rw [ih, ← refinedEwensProb_mul_deleteProb]
    rw [← mul_sum, sum_deleteProb, mul_one]

/-! ### Forgetting the classes -/

-- A partition has no zero part.
private lemma zero_notMem_partition {m : ℕ} (π : m.Partition) : 0 ∉ π.parts :=
  fun h => lt_irrefl 0 (π.parts_pos h)

-- Merging the components after one urn step.
private lemma merge_growAt (Λ' : MultiPartition k n) (l : Fin k) (i : ℕ)
    (hi : i = 0 ∨ i ∈ Λ'.parts l) :
    (growAt Λ' l i hi).merge.parts = (i + 1) ::ₘ Λ'.merge.parts.erase i := by
  have hl : l ∈ (univ : Finset (Fin k)) := mem_univ l
  change ∑ l', Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) l' =
    (i + 1) ::ₘ (∑ l', Λ'.parts l').erase i
  rw [sum_update_of_mem hl, ← add_sum_erase univ Λ'.parts hl, sdiff_singleton_eq_erase,
    Multiset.cons_add]
  congr 1
  rcases hi with rfl | hi
  · have h0 : 0 ∉ Λ'.parts l + ∑ x ∈ univ.erase l, Λ'.parts x := by
      rw [add_sum_erase univ Λ'.parts hl]
      exact zero_notMem_partition Λ'.merge
    rw [Multiset.erase_of_notMem h0, Multiset.erase_of_notMem (Λ'.zero_notMem_parts l)]
  · rw [Multiset.erase_add_left_pos _ hi]

/-- **Forgetting the classes turns the urn of Hoppe with `k` black balls into the urn of
Hoppe**: summed over the compositions `Λ` with a given union `π` of their components, the step
`coloredHoppeStep θ Λ' Λ` is the step `hoppeStep (∑ l, θ l)` of the urn of Hoppe with parameter
`θ_1 + ⋯ + θ_k` from the union of the components of `Λ'` to `π`, for all real `θ_l`. -/
theorem sum_coloredHoppeStep_merge (θ : Fin k → ℝ) (Λ' : MultiPartition k n)
    (π : (n + 1).Partition) :
    ∑ Λ : MultiPartition k (n + 1) with Λ.merge = π, coloredHoppeStep θ Λ' Λ =
      hoppeStep (∑ l, θ l) Λ'.merge π := by
  classical
  set M := Λ'.merge.parts with hM
  have hM0 : 0 ∉ M := zero_notMem_partition Λ'.merge
  -- For fixed `l` and `i`, only `growAt Λ' l i` contributes.
  have hstep : ∀ l, ∀ i ∈ insert 0 (Λ'.parts l).toFinset,
      (∑ Λ : MultiPartition k (n + 1) with Λ.merge = π,
        if Λ.parts = Function.update Λ'.parts l ((i + 1) ::ₘ (Λ'.parts l).erase i) then
          (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0) =
      if π.parts = (i + 1) ::ₘ M.erase i then
        (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0 := by
    intro l i hi
    have hv := mem_insert_zero_toFinset.mp hi
    have hiff : (growAt Λ' l i hv).merge = π ↔ π.parts = (i + 1) ::ₘ M.erase i := by
      rw [Nat.Partition.ext_iff, merge_growAt]
      exact eq_comm
    calc _ = ∑ Λ : MultiPartition k (n + 1), if Λ.parts = (growAt Λ' l i hv).parts then
          (if Λ.merge = π then (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) /
            (∑ l, θ l + n) else 0) else 0 := by
          rw [sum_filter]
          refine sum_congr rfl fun Λ _ => ?_
          change (if Λ.merge = π then (if Λ.parts = (growAt Λ' l i hv).parts then _ else 0)
            else 0) = _
          split_ifs <;> rfl
      _ = if (growAt Λ' l i hv).merge = π then
          (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0 :=
          sum_ite_parts_eq _ fun Λ => if Λ.merge = π then
            (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0
      _ = _ := by
          by_cases h : π.parts = (i + 1) ::ₘ M.erase i
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  -- Splitting off the new alleles, and extending the sizes of one component to those of all.
  have hcomp : ∀ l, (∑ i ∈ insert 0 (Λ'.parts l).toFinset,
      if π.parts = (i + 1) ::ₘ M.erase i then
        (if i = 0 then θ l else (i * Λ'.count l i : ℝ)) / (∑ l, θ l + n) else 0) =
      (if π.parts = 1 ::ₘ M then θ l / (∑ l, θ l + n) else 0) +
        ∑ j ∈ M.toFinset, if π.parts = (j + 1) ::ₘ M.erase j then
          (j * Λ'.count l j : ℝ) / (∑ l, θ l + n) else 0 := by
    intro l
    have h0 : (0 : ℕ) ∉ (Λ'.parts l).toFinset := by
      rw [Multiset.mem_toFinset]; exact Λ'.zero_notMem_parts l
    rw [sum_insert h0, Multiset.erase_of_notMem hM0]
    simp only [ite_true, zero_add]
    congr 1
    have hsub : (Λ'.parts l).toFinset ⊆ M.toFinset := fun j hj => by
      rw [Multiset.mem_toFinset] at hj ⊢
      exact Multiset.mem_sum.mpr ⟨l, mem_univ l, hj⟩
    rw [sum_subset hsub fun j hjM hj => ?_]
    · refine sum_congr rfl fun j hj => ?_
      have : j ≠ 0 := fun h => hM0 (h ▸ Multiset.mem_toFinset.mp hj)
      simp only [this, ite_false]
    · have hc : Λ'.count l j = 0 := Multiset.count_eq_zero.mpr (by simpa using hj)
      have hj0 : j ≠ 0 := fun h => hM0 (h ▸ Multiset.mem_toFinset.mp hjM)
      simp [hc, hj0]
  unfold coloredHoppeStep
  rw [sum_comm]
  rw [sum_congr rfl fun l _ => (sum_comm.trans (sum_congr rfl (hstep l))).trans (hcomp l),
    sum_add_distrib]
  unfold hoppeStep
  rw [← hM]
  congr 1
  · by_cases h : π.parts = 1 ::ₘ M
    · simp only [h, ite_true, ← sum_div]
    · simp only [h, ite_false, sum_const_zero]
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : π.parts = (j + 1) ::ₘ M.erase j
    · simp only [h, ite_true, ← sum_div, ← mul_sum]
      congr 2
      rw [hM]
      change ∑ l, ((Λ'.parts l).count j : ℝ) = ((Multiset.count j (∑ l, Λ'.parts l) : ℕ) : ℝ)
      rw [Multiset.count_sum']
      push_cast
      rfl
    · simp only [h, ite_false, sum_const_zero]

-- The empty sample has a single composition.
private lemma eq_of_zero (Λ Λ' : MultiPartition k 0) : Λ = Λ' := by
  have h : ∀ Λ'' : MultiPartition k 0, ∀ l, Λ''.parts l = 0 := by
    intro Λ'' l
    have hs : (Λ''.parts l).sum = 0 := Nat.le_zero.mp (Λ''.sum_parts_le l)
    rw [Multiset.sum_eq_zero_iff] at hs
    exact Multiset.eq_zero_of_forall_notMem fun j hj =>
      (Λ''.parts_pos l j hj).ne' (hs j hj)
  exact MultiPartition.ext (funext fun l => (h Λ l).trans (h Λ' l).symm)

/-- **Forgetting the classes of the urn of Hoppe with `k` black balls gives the urn of Hoppe**:
summed over the compositions `Λ` of `n` genes with a given union `π` of their components,
`coloredHoppeLaw θ n Λ` is `hoppeLaw (∑ l, θ l) n π`, for all real `θ_l`. So, for `θ_l > 0`, the
union of the components after `n` draws has the law of the allelic partition after `n` draws from
the urn of Hoppe with parameter `θ_1 + ⋯ + θ_k`. -/
theorem sum_coloredHoppeLaw_merge (θ : Fin k → ℝ) (π : n.Partition) :
    ∑ Λ : MultiPartition k n with Λ.merge = π, coloredHoppeLaw θ n Λ =
      hoppeLaw (∑ l, θ l) n π := by
  classical
  induction n with
  | zero =>
    let Λ₀ : MultiPartition k 0 := ⟨fun _ => 0, by simp, by simp⟩
    have hfilter : ({Λ | Λ.merge = π} : Finset (MultiPartition k 0)) = {Λ₀} := by
      ext Λ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => eq_of_zero Λ Λ₀, fun _ => Subsingleton.elim _ _⟩
    rw [hfilter, sum_singleton]
    rfl
  | succ n ih =>
    change ∑ Λ : MultiPartition k (n + 1) with Λ.merge = π,
      ∑ Λ' : MultiPartition k n, coloredHoppeLaw θ n Λ' * coloredHoppeStep θ Λ' Λ =
      ∑ π' : n.Partition, hoppeLaw (∑ l, θ l) n π' * hoppeStep (∑ l, θ l) π' π
    rw [sum_comm]
    simp_rw [← mul_sum, sum_coloredHoppeStep_merge]
    rw [← sum_fiberwise univ MultiPartition.merge]
    refine sum_congr rfl fun π' _ => ?_
    rw [← ih π', sum_mul]
    refine sum_congr rfl fun Λ' hΛ' => ?_
    rw [(mem_filter.mp hΛ').2]

/-- **Summing over the classes recovers the Ewens sampling formula** (Strahov 2026,
Proposition 5.1): for `θ = θ_1 + ⋯ + θ_k > 0`, the refined Ewens sampling formula summed over
the multiple partitions `Λ` of `n` whose components have union `π` is the Ewens sampling formula
`ewensProb θ π`. That is, if the allelic composition of a sample has law `refinedEwensProb θ`,
the allelic partition of the sample, with the classes not distinguished, has the law of the
Ewens sampling formula with parameter `θ`. -/
theorem sum_refinedEwensProb_merge_eq (θ : Fin k → ℝ) (hθ : 0 < ∑ l, θ l) (π : n.Partition) :
    ∑ Λ : MultiPartition k n with Λ.merge = π, refinedEwensProb θ Λ =
      ewensProb (∑ l, θ l) π := by
  simp_rw [← coloredHoppeLaw_eq_refinedEwensProb]
  rw [sum_coloredHoppeLaw_merge, hoppeLaw_eq_ewensProb hθ]

/-- **The refined Ewens sampling formula sums to one** (Strahov 2026, Proposition 2.1) over the
multiple partitions of `n`, for `θ_1 + ⋯ + θ_k > 0`. -/
theorem sum_refinedEwensProb (θ : Fin k → ℝ) (hθ : 0 < ∑ l, θ l) (n : ℕ) :
    ∑ Λ : MultiPartition k n, refinedEwensProb θ Λ = 1 := by
  rw [← sum_fiberwise univ MultiPartition.merge]
  simp_rw [sum_refinedEwensProb_merge_eq θ hθ]
  exact sum_ewensProb _ hθ n

-- The rising factorial is nonnegative at a nonnegative point.
private lemma ascPochhammer_eval_nonneg' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

/-- The refined Ewens sampling formula is nonnegative when every `θ_l ≥ 0`; with
`sum_refinedEwensProb` it is a probability distribution on the multiple partitions of `n` when
moreover `θ_1 + ⋯ + θ_k > 0`. -/
theorem refinedEwensProb_nonneg {θ : Fin k → ℝ} (hθ : ∀ l, 0 ≤ θ l) (Λ : MultiPartition k n) :
    0 ≤ refinedEwensProb θ Λ := by
  unfold refinedEwensProb refinedEwensConfigProb
  have hp := ascPochhammer_eval_nonneg' (sum_nonneg fun l _ => hθ l : 0 ≤ ∑ l, θ l) n
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) hp) (prod_nonneg fun l _ =>
    prod_nonneg fun j _ => ?_)
  exact div_nonneg (pow_nonneg (div_nonneg (hθ l) (Nat.cast_nonneg _)) _) (Nat.cast_nonneg _)

/-! ### The matrix form -/

/-- The multiple partition of `n` with `a l j` parts equal to `j` in its `l`-th component, for
`1 ≤ j ≤ n`, when `∑_l ∑_{j=1}^n j a l j = n`. -/
private def ofCounts (a : Fin k → ℕ → ℕ) (ha : ∑ l, ∑ j ∈ Icc 1 n, j * a l j = n) :
    MultiPartition k n where
  parts l := ∑ j ∈ Icc 1 n, Multiset.replicate (a l j) j
  parts_pos := by
    intro l j hj
    obtain ⟨j', hj', hm⟩ := Multiset.mem_sum.mp hj
    rw [Multiset.eq_of_mem_replicate hm]
    exact (mem_Icc.mp hj').1
  parts_sum := by
    simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
    exact (sum_congr rfl fun l _ => sum_congr rfl fun j _ => mul_comm _ _).trans ha

private lemma count_ofCounts {a : Fin k → ℕ → ℕ} (ha : ∑ l, ∑ j ∈ Icc 1 n, j * a l j = n)
    (l : Fin k) (i : ℕ) : (ofCounts a ha).count l i = if i ∈ Icc 1 n then a l i else 0 := by
  classical
  simp only [MultiPartition.count, ofCounts, Multiset.count_sum', Multiset.count_replicate]
  rw [sum_ite_eq']

-- Entries of a composition outside `1, …, n` vanish.
private lemma count_eq_zero_of_notMem (Λ : MultiPartition k n) (l : Fin k) {j : ℕ}
    (hj : j ∉ Icc 1 n) : Λ.count l j = 0 :=
  Multiset.count_eq_zero.mpr fun h => hj (mem_Icc.mpr ⟨Λ.parts_pos l j h, Λ.le_of_mem_parts h⟩)

-- A composition accounts for every gene: `∑_l ∑_{j=1}^n j a^{(l)}_j = n`.
private lemma sum_mul_count (Λ : MultiPartition k n) :
    ∑ l, ∑ j ∈ Icc 1 n, j * Λ.count l j = n := by
  classical
  refine Eq.trans (sum_congr rfl fun l _ => ?_) Λ.parts_sum
  rw [sum_multiset_count (Λ.parts l)]
  have hsub : (Λ.parts l).toFinset ⊆ Icc 1 n := fun j hj => by
    rw [Multiset.mem_toFinset] at hj
    exact mem_Icc.mpr ⟨Λ.parts_pos l j hj, Λ.le_of_mem_parts hj⟩
  rw [sum_subset hsub fun j _ hj => by
    rw [Multiset.count_eq_zero.mpr (by simpa using hj), zero_smul]]
  exact sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]; rfl

open scoped Classical in
/-- **The refined Ewens sampling formula as the law of the matrix** (Strahov 2026, (1.3) and
(2.5)): if `∑_l ∑_{j=1}^n j a l j = n`, exactly one multiple partition of `n` has the entries
`a l j` for `1 ≤ j ≤ n`, and its weight is `refinedEwensConfigProb θ n a`, for all real `θ_l`.
So, for `θ_l > 0`, if the allelic composition of a sample of `n` genes has the law
`refinedEwensProb θ`, the probability that its entries `A^{(l)}_j` equal `a l j` for every class
`l` and every `1 ≤ j ≤ n` is `n! / (θ)_n · ∏_l ∏_{j=1}^n (θ_l / j) ^ {a l j} / (a l j)!`. -/
theorem sum_refinedEwensProb_count_eq (θ : Fin k → ℝ) {a : Fin k → ℕ → ℕ}
    (ha : ∑ l, ∑ j ∈ Icc 1 n, j * a l j = n) :
    ∑ Λ : MultiPartition k n with ∀ l, ∀ j ∈ Icc 1 n, Λ.count l j = a l j,
      refinedEwensProb θ Λ = refinedEwensConfigProb θ n a := by
  have h₀ : ∀ l, ∀ j ∈ Icc 1 n, (ofCounts a ha).count l j = a l j := fun l j hj => by
    rw [count_ofCounts, ite_eq_left hj]
  have hfilter : ({Λ | ∀ l, ∀ j ∈ Icc 1 n, Λ.count l j = a l j} :
      Finset (MultiPartition k n)) = {ofCounts a ha} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨by simpa using h₀, fun Λ hΛ => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hΛ
    refine MultiPartition.ext (funext fun l => Multiset.ext.mpr fun j => ?_)
    change Λ.count l j = (ofCounts a ha).count l j
    by_cases hj : j ∈ Icc 1 n
    · rw [hΛ l j hj, h₀ l j hj]
    · rw [count_eq_zero_of_notMem Λ l hj, count_eq_zero_of_notMem _ l hj]
  rw [hfilter, sum_singleton]
  unfold refinedEwensProb refinedEwensConfigProb
  congr 1
  exact prod_congr rfl fun l _ => prod_congr rfl fun j hj => by rw [h₀ l j hj]

open scoped Classical in
/-- A matrix with `∑_l ∑_{j=1}^n j a l j ≠ n` agrees at `1 ≤ j ≤ n` with no allelic composition
of `n` genes, so the refined Ewens weights of the matching compositions sum to zero (the
probability of such a matrix, for `θ_l > 0`); `refinedEwensConfigProb θ n a` itself need not
vanish. -/
theorem sum_refinedEwensProb_count_eq_zero (θ : Fin k → ℝ) {a : Fin k → ℕ → ℕ}
    (ha : ∑ l, ∑ j ∈ Icc 1 n, j * a l j ≠ n) :
    ∑ Λ : MultiPartition k n with ∀ l, ∀ j ∈ Icc 1 n, Λ.count l j = a l j,
      refinedEwensProb θ Λ = 0 := by
  refine sum_eq_zero fun Λ hΛ => absurd ?_ ha
  simp only [mem_filter, mem_univ, true_and] at hΛ
  exact (sum_congr rfl fun l _ => sum_congr rfl fun j hj => by rw [hΛ l j hj]).trans
    (sum_mul_count Λ)

/-! ### Samples of labelled genes -/

namespace MultiPartition

/-- The **allelic composition of a sample of labelled genes** (Strahov 2026, §1.2.3): for genes
`i : Fin n` carrying the alleles `y i`, two genes carrying the same allele when their labels
agree, and the allele `v` being of class `c v`, the multiple partition of `n` whose `l`-th
component lists, for each allele `v` of class `l` present in the sample, its number
`#{i | y i = v}` of copies. Its entry `count l j` is the number `A^{(l)}_j` of alleles of
class `l` represented exactly `j` times in the sample. -/
def ofLabels {α : Type*} [DecidableEq α] (c : α → Fin k) (y : Fin n → α) :
    MultiPartition k n where
  parts l := ({v ∈ univ.image y | c v = l} : Finset α).val.map fun v => #{i | y i = v}
  parts_pos := by
    intro l j hj
    simp only [Multiset.mem_map, Finset.mem_val, mem_filter, mem_image, mem_univ, true_and] at hj
    obtain ⟨v, ⟨⟨i, rfl⟩, -⟩, rfl⟩ := hj
    exact card_pos.mpr ⟨i, by simp⟩
  parts_sum := by
    simp only [sum_map_val]
    rw [sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) (fun v => #{i | y i = v})]
    exact (card_eq_sum_card_image y univ).symm.trans (card_fin n)

end MultiPartition

/-- **Multinomial sampling from given allele frequencies** (Strahov 2026, (4.5)): for the
frequencies `x l j` of the alleles `(l, j)`, the `j`-th allele of class `l` (`j : ℕ`), the
probability that `n` independent draws from these frequencies have allelic composition `Λ`,
the class of the allele `(l, j)` being `l`: the sum, over the sequences `s` of `n` alleles whose
composition (`MultiPartition.ofLabels Prod.fst s`) is `Λ`, of `∏_i x (s i)`. It is meant for
nonnegative frequencies with `∑_{l, j} x l j = 1` (negative entries are read as `0`). -/
def sampleProb (x : Fin k → ℕ → ℝ) (Λ : MultiPartition k n) : ℝ≥0∞ :=
  ∑' s : Fin n → Fin k × ℕ,
    if MultiPartition.ofLabels Prod.fst s = Λ then ∏ i, ENNReal.ofReal (x (s i).1 (s i).2) else 0

end Domains.Biology.PopulationGenetics.RefinedEwens
