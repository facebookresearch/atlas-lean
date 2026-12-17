/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import Mathlib.Data.Finset.Card

/-!
# Groupwise maximin share fairness

Agents with additive valuations `v : ι → γ → ℝ` share the goods of a finite type `γ` by an
allocation `X : γ → ι`, as in `MathlibExt.GameTheory.FairDivision.Indivisible`. The maximin share
of an agent `i` restricted to a finite group `S ∋ i` of agents is its maximin share when the goods
that the agents of `S` hold are divided among them. An allocation is α-groupwise maximin share
fair (α-GMMS) if every agent values its own bundle at least α times each of its restricted maximin
shares, and α-pairwise maximin share fair (α-PMMS) if this holds for the groups of two agents.

## Main definitions

* `restrictedMaximinShare v X S i`: the maximin share `μ_i^S(X)` of `i ∈ S` restricted to `S`,
  the maximin share `maximinShare` of `i` in the instance with agents `S` and goods
  `⋃_{k ∈ S} X_k`.
* `IsAlphaGMMS v X α`: `α * μ_i^S(X) ≤ v_i(X_i)` for every finite set `S` of agents and every
  `i ∈ S`.
* `IsAlphaPMMS v X α`: `α * μ_i^{{i, j}}(X) ≤ v_i(X_i)` for any two distinct agents `i ≠ j`.

## Main results

* `forall_card_eq_two_iff_isAlphaPMMS`: the condition of α-GMMS for the two-element groups of
  agents is α-PMMS.
* `restrictedMaximinShare_univ_and_alphaMMS_iff`: the maximin share restricted to the group of all
  agents is `maximinShare`, so the condition of α-GMMS for that group is α-MMS,
  `∀ i, α * maximinShare v i ≤ value v X i`.

## Implementation notes

The page and both sources take finitely many agents with nonnegative additive valuations, and the
page takes `α ∈ (0, 1]`. Here the good values are any reals, `α` is any real number, and in the
definitions the agents form any type. An allocation is a map `γ → ι`, so every good is allocated,
and the partitions in a maximin share may have empty parts, as in `maximinShare`.

Barman et al. (Definition 3, p. 5) define α-GMMS by `v_i(X_i) ≥ α GMMS_i`, where `GMMS_i` is the
largest `μ_i^J(X)` over the groups `J ∋ i`; for `α ≥ 0` this is the condition for every group, which
Amanatidis et al. (Definition 2.6, p. 5) state and `IsAlphaGMMS` takes. Amanatidis et al.
(Definition 2.5, p. 5) state α-PMMS for every pair of agents `i, j`, and `IsAlphaPMMS` takes two
distinct agents, the page's two-element groups; in their setting the condition for `i = j` holds
whenever `α ∈ (0, 1]`, as `2 μ_i(2, X_i) ≤ v_i(X_i)` (p. 5). α-MMS (Amanatidis et al., Definition
2.4, p. 5) is written out as `∀ i, α * maximinShare v i ≤ value v X i`.

`restrictedMaximinShare_univ_and_alphaMMS_iff` rests on the invariance of `maximinShare` under a
relabelling of the agents and of the goods, proved here for the agents of `Finset.univ` and the
goods that they hold.

## References

* S. Barman, A. Biswas, S. K. Krishnamurthy and Y. Narahari, *Groupwise maximin fair allocation
  of indivisible goods*, Proceedings of the AAAI Conference on Artificial Intelligence 32(1)
  (2018), numbering of arXiv:1711.07621v1 (the version read).
* G. Amanatidis, E. Markakis and A. Ntokos, *Multiple birds with one stone: beating 1/2 for EFX
  and GMMS via envy cycle elimination*, Theoretical Computer Science 841 (2020) 94–109,
  numbering of arXiv:1909.07650v2 (the version read).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

variable {ι γ : Type*}

/-- **Maximin share restricted to a group of agents.** Let the agents form a type $N$ and the goods
a finite type $M$, let each agent $i$ value each set $B$ of goods additively, as
$v_i(B) = \sum_{g \in B} v_i(g)$ with real values $v_i(g)$, and let $X$ be an allocation, which
gives each good $g$ to the agent $X(g)$, so that agent $k$ receives the bundle
$X_k = \{g \in M : X(g) = k\}$. For a finite set $S$ of agents and $i \in S$, the maximin share
of $i$ restricted to $S$ is

$$\mu_i^S(X) = \max_{(P_k)_{k \in S}} \min_{k \in S} v_i(P_k),$$

the maximum over the partitions $(P_k)_{k \in S}$ of $\bigcup_{k \in S} X_k$ into $\lvert S\rvert$
bundles indexed by $S$, some of which may be empty.

Source: introduced here, for the maximin share $\mu_i^{\lvert J\rvert}(\bigcup_{j \in J} A_j)$ of
an agent $i$ in a group $J$ of agents, as defined by S. Barman, A. Biswas, S. K. Krishnamurthy and
Y. Narahari, *Groupwise maximin fair allocation of indivisible goods*, Proceedings of the AAAI
Conference on Artificial Intelligence 32(1) (2018), numbering of arXiv:1711.07621v1 (the version
read) (Section 2, p. 5), which is stated there for finitely many agents with nonnegative additive
valuations (Section 2, p. 4). -/
noncomputable def restrictedMaximinShare [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (X : γ → ι) (S : Finset ι) (i : S) : ℝ :=
  haveI : Nonempty S := ⟨i⟩
  maximinShare (fun (k : S) (g : {g // X g ∈ S}) => v k g) i

/-- **α-groupwise maximin share fairness.** Let the agents form a type $N$ and the goods a finite
type $M$, let each agent $i$ value each set $B$ of goods additively, as
$v_i(B) = \sum_{g \in B} v_i(g)$ with real values $v_i(g)$, let $X$ be an allocation, which gives
each good $g$ to the agent $X(g)$, so that agent $k$ receives the bundle
$X_k = \{g \in M : X(g) = k\}$, and let $\alpha$ be a real number. The allocation $X$ is
$\alpha$-GMMS ($\alpha$-groupwise maximin share fair) if $v_i(X_i) \ge \alpha\, \mu_i^S(X)$ for
every finite set $S$ of agents and every $i \in S$, where $\mu_i^S(X)$, the maximin share of $i$
restricted to $S$, is the maximum over the partitions $(P_k)_{k \in S}$ of $\bigcup_{k \in S} X_k$
into $\lvert S\rvert$ bundles indexed by $S$, some of which may be empty, of
$\min_{k \in S} v_i(P_k)$.

Source: introduced here, for the $\alpha$-groupwise maximin share allocations of S. Barman,
A. Biswas, S. K. Krishnamurthy and Y. Narahari, *Groupwise maximin fair allocation of indivisible
goods*, Proceedings of the AAAI Conference on Artificial Intelligence 32(1) (2018), numbering of
arXiv:1711.07621v1 (the version read) (Section 2, Definition 3, p. 5), and of G. Amanatidis,
E. Markakis and A. Ntokos, *Multiple birds with one stone: beating 1/2 for EFX and GMMS via envy
cycle elimination*, Theoretical Computer Science 841 (2020) 94–109, numbering of
arXiv:1909.07650v2 (the version read) (Section 2.1, Definition 2.6, p. 5), which are stated there
for finitely many agents with nonnegative additive valuations (Section 2, p. 4, of each). -/
def IsAlphaGMMS [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (X : γ → ι) (α : ℝ) : Prop :=
  ∀ (S : Finset ι) (i : S), α * restrictedMaximinShare v X S i ≤ value v X i

/-- **α-pairwise maximin share fairness.** Let the agents form a type $N$ and the goods a finite
type $M$, let each agent $i$ value each set $B$ of goods additively, as
$v_i(B) = \sum_{g \in B} v_i(g)$ with real values $v_i(g)$, let $X$ be an allocation, which gives
each good $g$ to the agent $X(g)$, so that agent $k$ receives the bundle
$X_k = \{g \in M : X(g) = k\}$, and let $\alpha$ be a real number. The allocation $X$ is
$\alpha$-PMMS ($\alpha$-pairwise maximin share fair) if $v_i(X_i) \ge \alpha\, \mu_i^{\{i, j\}}(X)$
for any two distinct agents $i \ne j$, where $\mu_i^{\{i, j\}}(X)$, the maximin share of $i$
restricted to $\{i, j\}$, is the maximum over the partitions $(P_i, P_j)$ of $X_i \cup X_j$ into
two bundles, which may be empty, of $\min(v_i(P_i), v_i(P_j))$.

Source: introduced here, for the $\alpha$-pairwise maximin share allocations of G. Amanatidis,
E. Markakis and A. Ntokos, *Multiple birds with one stone: beating 1/2 for EFX and GMMS via envy
cycle elimination*, Theoretical Computer Science 841 (2020) 94–109, numbering of
arXiv:1909.07650v2 (the version read) (Section 2.1, Definition 2.5, p. 5), which are stated there
with the condition for every pair of agents $i, j$, for finitely many agents with nonnegative
additive valuations (Section 2, p. 4). -/
def IsAlphaPMMS [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (X : γ → ι) (α : ℝ) : Prop :=
  ∀ i j : ι, i ≠ j →
    α * restrictedMaximinShare v X {i, j} ⟨i, Finset.mem_insert_self i {j}⟩ ≤ value v X i

section maximinShare

variable [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]

-- The least value to `i` of a bundle of `A`.
private noncomputable def minBundleValue (v : ι → γ → ℝ) (i : ι) (A : γ → ι) : ℝ :=
  (Finset.univ.image (fun j : ι => bundleValue v i (bundle A j))).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

private theorem maximinShare_eq_max' (v : ι → γ → ℝ) (i : ι) :
    haveI : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
    maximinShare v i = (Finset.univ.image (minBundleValue v i)).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty) := rfl

private theorem le_maximinShare_of_forall_le (v : ι → γ → ℝ) (i : ι) (A : γ → ι) {t : ℝ}
    (h : ∀ j, t ≤ bundleValue v i (bundle A j)) : t ≤ maximinShare v i := by
  rw [maximinShare_eq_max']
  refine le_trans ?_ (Finset.le_max' _ (minBundleValue v i A) (Finset.mem_image_of_mem _
    (Finset.mem_univ A)))
  exact Finset.le_min' _ _ _ (fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact h j)

private theorem maximinShare_le_of_forall_exists (v : ι → γ → ℝ) (i : ι) {t : ℝ}
    (h : ∀ A : γ → ι, ∃ j, bundleValue v i (bundle A j) ≤ t) : maximinShare v i ≤ t := by
  rw [maximinShare_eq_max']
  refine Finset.max'_le _ _ _ (fun y hy => ?_)
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j, hj⟩ := h A
  exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hj

private theorem exists_le_bundleValue_maximinShare (v : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare v i ≤ bundleValue v i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((Finset.univ : Finset (γ → ι)).image (minBundleValue v i))
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [maximinShare_eq_max', ← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private theorem exists_bundleValue_le_maximinShare (v : ι → γ → ℝ) (i : ι) (A : γ → ι) :
    ∃ j, bundleValue v i (bundle A j) ≤ maximinShare v i := by
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((Finset.univ : Finset ι).image (fun j : ι => bundleValue v i (bundle A j)))
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨j, ?_⟩
  rw [hj]
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  rw [maximinShare_eq_max']
  exact Finset.le_max' _ (minBundleValue v i A) (Finset.mem_image_of_mem _ (Finset.mem_univ A))

-- The maximin share is invariant under a relabelling of the agents and of the goods.
private theorem maximinShare_equiv {ι' γ' : Type*} [Fintype ι'] [Fintype γ'] [DecidableEq γ']
    [DecidableEq ι'] [Nonempty ι'] (e : ι' ≃ ι) (f : γ' ≃ γ) (v : ι → γ → ℝ) (i' : ι') :
    maximinShare (fun k g => v (e k) (f g)) i' = maximinShare v (e i') := by
  -- bundle values correspond along the relabelling
  have key : ∀ (A' : γ' → ι') (k : ι'),
      bundleValue (fun k g => v (e k) (f g)) i' (bundle A' k) =
        bundleValue v (e i') (bundle (fun g => e (A' (f.symm g))) (e k)) := by
    intro A' k
    unfold bundleValue bundle
    refine Finset.sum_equiv f (fun g' => ?_) (fun g' _ => rfl)
    simp
  apply le_antisymm
  · apply maximinShare_le_of_forall_exists
    intro A'
    obtain ⟨j, hj⟩ := exists_bundleValue_le_maximinShare v (e i') (fun g => e (A' (f.symm g)))
    exact ⟨e.symm j, by rw [key]; simpa using hj⟩
  · obtain ⟨A, hA⟩ := exists_le_bundleValue_maximinShare v (e i')
    apply le_maximinShare_of_forall_le _ _ (fun g' => e.symm (A (f g')))
    intro k
    rw [key]
    simpa using hA (e k)

end maximinShare

section restricted

variable [Fintype γ] [DecidableEq γ] [DecidableEq ι] (v : ι → γ → ℝ) (X : γ → ι)

-- A lower bound: the least value to `i` of a bundle of one partition.
theorem le_restrictedMaximinShare_of_forall_le (S : Finset ι) (i : S)
    (P : {g // X g ∈ S} → S) {t : ℝ}
    (h : ∀ k, t ≤ bundleValue (fun (k : S) (g : {g // X g ∈ S}) => v k g) i (bundle P k)) :
    t ≤ restrictedMaximinShare v X S i := by
  have : Nonempty S := ⟨i⟩
  exact le_maximinShare_of_forall_le _ _ P h

-- An upper bound: every partition has a bundle of value to `i` at most `t`.
theorem restrictedMaximinShare_le_of_forall_exists (S : Finset ι) (i : S) {t : ℝ}
    (h : ∀ P : {g // X g ∈ S} → S,
      ∃ k, bundleValue (fun (k : S) (g : {g // X g ∈ S}) => v k g) i (bundle P k) ≤ t) :
    restrictedMaximinShare v X S i ≤ t := by
  have : Nonempty S := ⟨i⟩
  exact maximinShare_le_of_forall_exists _ _ h

private theorem restrictedMaximinShare_congr {S T : Finset ι} (h : S = T) {i : ι} (hS : i ∈ S)
    (hT : i ∈ T) :
    restrictedMaximinShare v X S ⟨i, hS⟩ = restrictedMaximinShare v X T ⟨i, hT⟩ := by
  subst h
  rfl

/-- **The two-element groups give α-PMMS.** Let the agents form a type $N$ and the goods a
finite type $M$, let each agent $i$ value each set $B$ of goods additively, as
$v_i(B) = \sum_{g \in B} v_i(g)$ with real values $v_i(g)$, let $X$ be an allocation, which gives
each good $g$ to the agent $X(g)$, so that agent $k$ receives the bundle
$X_k = \{g \in M : X(g) = k\}$, and let $\alpha$ be a real number. Then
$v_i(X_i) \ge \alpha\, \mu_i^S(X)$ for every two-element set $S$ of agents and every $i \in S$ if
and only if $X$ is $\alpha$-PMMS: $v_i(X_i) \ge \alpha\, \mu_i^{\{i, j\}}(X)$ for any two distinct
agents $i \ne j$. Here $\mu_i^S(X)$, the maximin share of $i$ restricted to $S$, is the maximum
over the partitions $(P_k)_{k \in S}$ of $\bigcup_{k \in S} X_k$ into $\lvert S\rvert$ bundles
indexed by $S$, some of which may be empty, of $\min_{k \in S} v_i(P_k)$.

Source: derived here, from the definitions of $\alpha$-pairwise and $\alpha$-groupwise maximin
share allocations of G. Amanatidis, E. Markakis and A. Ntokos, *Multiple birds with one stone:
beating 1/2 for EFX and GMMS via envy cycle elimination*, Theoretical Computer Science 841 (2020)
94–109, numbering of arXiv:1909.07650v2 (the version read) (Section 2.1, Definitions 2.5 and 2.6,
p. 5). -/
theorem forall_card_eq_two_iff_isAlphaPMMS (α : ℝ) :
    (∀ S : Finset ι, S.card = 2 → ∀ i : S, α * restrictedMaximinShare v X S i ≤ value v X i) ↔
      IsAlphaPMMS v X α := by
  constructor
  · intro h i j hij
    exact h {i, j} (Finset.card_pair hij) ⟨i, Finset.mem_insert_self i {j}⟩
  · rintro h S hS ⟨i, hi⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    rcases Finset.mem_insert.mp hi with rfl | hib
    · exact h i b hab
    · rw [Finset.mem_singleton] at hib
      subst hib
      rw [restrictedMaximinShare_congr v X (Finset.pair_comm a i) hi (Finset.mem_insert_self i {a})]
      exact h i a (Ne.symm hab)

/-- **The group of all agents recovers α-MMS.** Let the agents form a finite nonempty type $N$
and the goods a finite type $M$, let each agent $i$ value each set $B$ of goods additively, as
$v_i(B) = \sum_{g \in B} v_i(g)$ with real values $v_i(g)$, let $X$ be an allocation, which gives
each good $g$ to the agent $X(g)$, so that agent $k$ receives the bundle
$X_k = \{g \in M : X(g) = k\}$, and let $\alpha$ be a real number. For every agent $i$, the maximin
share of $i$ restricted to $N$ is the maximin share of $i$:
$\mu_i^N(X) = \mu_i = \max_{(P_k)_{k \in N}} \min_{k \in N} v_i(P_k)$, the maximum over the
partitions $(P_k)_{k \in N}$ of $M$ into $\lvert N\rvert$ bundles indexed by $N$, some of which
may be empty. Hence $v_i(X_i) \ge \alpha\, \mu_i^N(X)$ for every agent $i$ if and only if $X$ is
$\alpha$-MMS: $v_i(X_i) \ge \alpha\, \mu_i$ for every agent $i$.

Source: derived here, from the definitions of the maximin share and of $\alpha$-maximin share
allocations of G. Amanatidis, E. Markakis and A. Ntokos, *Multiple birds with one stone: beating
1/2 for EFX and GMMS via envy cycle elimination*, Theoretical Computer Science 841 (2020) 94–109,
numbering of arXiv:1909.07650v2 (the version read) (Section 2.1, Definitions 2.3 and 2.4,
pp. 4–5). -/
theorem restrictedMaximinShare_univ_and_alphaMMS_iff [Fintype ι] [Nonempty ι] (α : ℝ) :
    (∀ i, restrictedMaximinShare v X Finset.univ ⟨i, Finset.mem_univ i⟩ = maximinShare v i) ∧
      ((∀ i : (Finset.univ : Finset ι),
          α * restrictedMaximinShare v X Finset.univ i ≤ value v X i) ↔
        ∀ i, α * maximinShare v i ≤ value v X i) := by
  have key : ∀ i, restrictedMaximinShare v X Finset.univ ⟨i, Finset.mem_univ i⟩ =
      maximinShare v i := fun i => by
    have : Nonempty (Finset.univ : Finset ι) := ⟨⟨i, Finset.mem_univ i⟩⟩
    exact maximinShare_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ)
      (Equiv.subtypeUnivEquiv fun g => Finset.mem_univ (X g)) v ⟨i, Finset.mem_univ i⟩
  refine ⟨key, fun h i => ?_, fun h i => ?_⟩
  · simpa [key] using h ⟨i, Finset.mem_univ i⟩
  · simpa [key] using h i.1

end restricted

end MathlibExt.GameTheory.FairDivision.Indivisible
