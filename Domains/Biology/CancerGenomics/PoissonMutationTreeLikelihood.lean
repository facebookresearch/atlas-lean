/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Poisson mutation likelihood on time-resolved mutation trees

A mutation tree `T` has nodes `0, …, n` and root `0`; node `i` stands for the mutation that
created subclone `i`, and the children of `i` are the subclones born from `i`. Subclone `i` is born
at time `t_i` (`t_0 = 0`), all subclones are sampled at the common time `H`, and subclone `i`
acquires new mutations as a Poisson process of rate `θ_i > 0`, its mutability. Sibling birth
orders are not determined by `T`: an ordering `σ_i = (σ_{i,0} = i, σ_{i,1}, …, σ_{i,d_i})` of the
`d_i` children of every node `i` fixes a time-resolved binary phylogeny, with
`t_{σ_{i,0}} ≤ t_{σ_{i,1}} ≤ ⋯ ≤ t_{σ_{i,d_i}} ≤ H`. Gaps between consecutive births from clone `i`
are Erlang with shape `2` and rate `θ_i`, and the last interval before sampling is exponential, so
(Tsyvina, Zelikovsky, Snir and Skums 2020, Eqs. 1–2)

`p(T | θ, t, H, σ) = ∏_i P_i`, where
`P_i = (∏_{j=1}^{d_i} θ_i² Δ_{i,j} e^{-θ_i Δ_{i,j}}) θ_i e^{-θ_i E_i}`,

`L(T | θ, t, H, σ) = ∑_i θ_i t_i + ∑_i ∑_{j=1}^{d_i} log Δ_{i,j} - H ∑_i θ_i + ∑_i c_i log θ_i`,

with the gaps `Δ_{i,j} = t_{σ_{i,j}} - t_{σ_{i,j-1}}` between consecutive births from clone `i`,
the last interval `E_i = H - t_{σ_{i,d_i}}` before sampling and `c_i = 2 d_i + 1`.

**Encoding.** The ordering of the children of node `i` is a list `σ i` (`IsChildOrdering`); the
pairs `(σ_{i,j-1}, σ_{i,j})`, `j = 1, …, d_i`, are `birthPairs i (σ i)`, and `σ_{i,d_i}` is
`(σ i).getLastD i`, which is `i` itself when `i` has no children. The likelihood and the
log-likelihood depend on the tree only through the orderings, and `d_i` is the length of `σ i`,
which equals the out-degree of `i` for an ordering of the tree (`IsBirthOrdering.length_eq_card`).

**The optimization problem.** For a subclone `k` and a horizon `h`, the subtree problem maximizes
the factors of the clones of the subtree of `k` over the orderings of the tree and the feasible
times with `t_k = 0` (`IsFeasibleFrom`): its optimal value is `optimalLikelihood T θ k h`. For
positive rates and `H > 0`, the source's `L_{T,θ}(H) = max_{σ,t} L(T | θ, t, H, σ)` (Eq. 5) is
`log (optimalLikelihood T θ 0 H)`. At `H = 0` every feasible time is `0`, so the optimal value is
`0` when the tree has an edge, and its logarithm is `Real.log 0 = 0` rather than `-∞`.
`rootRecurrence T θ σ₀ H` is the term of the root ordering `σ₀` in the exact multiplicative form of
the source's recurrence (Lemma 1, Eq. 6), with the subtrees' optimal values. The theorems about
these optima are in
`WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted`.

## Main definitions

* `MutationTree n`, `MutationTree.children`, `MutationTree.subtree`: rooted trees on `Fin (n + 1)`.
* `IsChildOrdering`, `IsBirthOrdering`: the orderings `σ`.
* `likelihood σ θ t H`, `logLikelihood σ θ t H`: Eqs. 1 and 2.
* `mleRates σ t H`: `(2 d_i + 1) / (H - t_i)`; `emRates σ t H`: `d_i / (H - t_i)` (Eq. 4).
* `subtreeLikelihood`, `IsFeasibleFrom`, `optimalLikelihood`, `IsOptimalAt`, `rootRecurrence`.

## Main results

* `poisson_mutation_likelihood`: `log p = L`, concavity of `L` in `(t, H)`, `∂L/∂θ_i`, the strict
  maximizer `θ_i = (2 d_i + 1) / (H - t_i)` and its comparison with the expected-rate update.
* `bddAbove_optimalLikelihood_set`, `nonempty_optimalLikelihood_set`: the optimal value is the
  supremum of a nonempty bounded set for `h ≥ 0`.

## References

* V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, *Inference of mutability landscapes of tumors
  from single cell sequencing data*, PLoS Computational Biology 16(11) (2020), e1008454,
  Section 2.1 (Eqs. 1–3) and Section 2.2 (Eqs. 4–6), <https://doi.org/10.1371/journal.pcbi.1008454>,
  PMCID PMC7728263.
-/

@[expose] public section

open Real Finset

namespace Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood

/-- **Mutation tree.** A rooted tree on the nodes `0, …, n` (`Fin (n + 1)`) with root `0`, given
by its parent map: `parent i` is the parent of node `i ≠ 0`, the root is its own parent (a
convention), and every node reaches the root by taking parents repeatedly, so that the parent map
has no cycle other than the root's loop.

Source: V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, PLoS Computational Biology 16(11) (2020)
e1008454, PMC7728263, Section 2.1 ("Time-aware phylogenetic model"): a mutation tree with vertex
`0` the root and mutations `0, …, n`; encoding by a parent map is original to this
formalization. -/
structure MutationTree (n : ℕ) where
  /-- The parent of each node; the root `0` is its own parent. -/
  parent : Fin (n + 1) → Fin (n + 1)
  /-- The root is its own parent. -/
  parent_zero : parent 0 = 0
  /-- Every node reaches the root by taking parents repeatedly. -/
  exists_iterate_parent_eq_zero : ∀ i, ∃ m : ℕ, parent^[m] i = 0

namespace MutationTree

variable {n : ℕ} (T : MutationTree n)

/-- **Children in a mutation tree.** The children of node `i`: the nodes `c ≠ 0` whose parent is
`i`. Their number is the out-degree `d_i` of `i`. -/
def children (i : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {c | c ≠ 0 ∧ T.parent c = i}

open scoped Classical in
/-- **Subtree of a mutation tree.** The nodes of the subtree `T_k` rooted at `k`: the nodes `i`
from which repeatedly taking parents reaches `k` (`k` itself included). -/
noncomputable def subtree (k : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  {i | ∃ m : ℕ, T.parent^[m] i = k}

end MutationTree

variable {n : ℕ}

/-- **Ordering of the children of a node.** A list `l` orders the children of node `i` of `T` when
it lists each child of `i` exactly once and nothing else: `l = (σ_{i,1}, …, σ_{i,d_i})` in birth
order.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1: the ordering
`σ_i = (σ_{i,0}, σ_{i,1}, …, σ_{i,d_i})` of the offspring of node `i`; the list leaves out
`σ_{i,0} = i`. -/
def IsChildOrdering (T : MutationTree n) (i : Fin (n + 1)) (l : List (Fin (n + 1))) : Prop :=
  l.Nodup ∧ ∀ c, c ∈ l ↔ c ∈ T.children i

/-- **Birth ordering of a mutation tree.** A family `σ` of lists such that `σ i` orders the
children of every node `i` (`IsChildOrdering`); it determines a time-resolved binary phylogeny
`B(T)`.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1: "the topology of a binary phylogeny
`B(T)` is uniquely determined by the orderings `σ_i`". -/
def IsBirthOrdering (T : MutationTree n) (σ : Fin (n + 1) → List (Fin (n + 1))) : Prop :=
  ∀ i, IsChildOrdering T i (σ i)

/-- **Consecutive births from a clone.** For a node `i` and the list `l = (σ_{i,1}, …, σ_{i,d})`
of its children in birth order, the pairs `(σ_{i,j-1}, σ_{i,j})`, `j = 1, …, d`, with
`σ_{i,0} = i`: the list `zip (i :: l) l`. -/
def birthPairs (i : Fin (n + 1)) (l : List (Fin (n + 1))) : List (Fin (n + 1) × Fin (n + 1)) :=
  List.zip (i :: l) l

/-- **Likelihood factor of one clone.** For a rate `a`, times `t`, sampling time `H`, a node `i`
and the list `l = (σ_{i,1}, …, σ_{i,d})` of its children in birth order, the factor
`(∏_{j=1}^{d} a² Δ_j e^{-a Δ_j}) · a e^{-a (H - t_{σ_{i,d}})}`, `Δ_j = t_{σ_{i,j}} - t_{σ_{i,j-1}}`,
of clone `i` in Eq. 1, with `σ_{i,0} = i` and `σ_{i,d} = l.getLastD i` (which is `i` when
`d = 0`): Erlang densities of shape `2` and rate `a` for the gaps between consecutive births and
an exponential factor for the last interval before sampling.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 1 and the edge probabilities
`p(e) = θ_k² (t_j - t_i) e^{-θ_k (t_j - t_i)}` and `p(e) = θ_k e^{-θ_k (H - t_i)}`. -/
noncomputable def cloneFactor (a : ℝ) (t : Fin (n + 1) → ℝ) (H : ℝ) (i : Fin (n + 1))
    (l : List (Fin (n + 1))) : ℝ :=
  ((birthPairs i l).map fun p => a ^ 2 * (t p.2 - t p.1) * exp (-(a * (t p.2 - t p.1)))).prod *
    (a * exp (-(a * (H - t (l.getLastD i)))))

/-- **Poisson mutation likelihood of a time-resolved mutation tree.** For orderings `σ`, rates
`θ`, birth times `t` and sampling time `H`, the likelihood
`p(T | θ, t, H, σ) = ∏_{i=0}^{n} (∏_{j=1}^{d_i} θ_i² Δ_{i,j} e^{-θ_i Δ_{i,j}}) θ_i e^{-θ_i E_i}`
with `Δ_{i,j} = t_{σ_{i,j}} - t_{σ_{i,j-1}}` and `E_i = H - t_{σ_{i,d_i}}`: the product of the
factors `cloneFactor (θ i) t H i (σ i)`, with `σ_{i,0} = i` and `d_i` the length of `σ i`.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 1. -/
noncomputable def likelihood (σ : Fin (n + 1) → List (Fin (n + 1))) (θ t : Fin (n + 1) → ℝ)
    (H : ℝ) : ℝ :=
  ∏ i, cloneFactor (θ i) t H i (σ i)

/-- **Log-likelihood of a time-resolved mutation tree.**
`L(T | θ, t, H, σ) = ∑_i θ_i t_i + ∑_i ∑_{j=1}^{d_i} log Δ_{i,j} - (∑_i θ_i) H + ∑_i c_i log θ_i`
with `Δ_{i,j} = t_{σ_{i,j}} - t_{σ_{i,j-1}}`, `c_i = 2 d_i + 1`, `σ_{i,0} = i` and `d_i` the
length of `σ i`. It is `log p` when the rates and the gaps between consecutive births are
positive (`poisson_mutation_likelihood`); elsewhere `Real.log`
takes its junk values (`log 0 = 0`).

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 2. -/
noncomputable def logLikelihood (σ : Fin (n + 1) → List (Fin (n + 1))) (θ t : Fin (n + 1) → ℝ)
    (H : ℝ) : ℝ :=
  ∑ i, θ i * t i + ∑ i, ((birthPairs i (σ i)).map fun p => log (t p.2 - t p.1)).sum -
    (∑ i, θ i) * H + ∑ i, (2 * ((σ i).length : ℝ) + 1) * log (θ i)

/-- **Maximum-likelihood mutation rates.** For birth times `t` and sampling time `H`, the rates
`θ_i = (2 d_i + 1) / (H - t_i)`, `d_i` the length of `σ i`: the zero of
`∂L/∂θ_i = t_i - H + (2 d_i + 1) / θ_i`, and the unique maximizer of `L` over positive rates when
`t_i < H` for all `i` (`poisson_mutation_likelihood`).

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1, Eq. 2 (the maximizer is derived from it
here). -/
noncomputable def mleRates (σ : Fin (n + 1) → List (Fin (n + 1))) (t : Fin (n + 1) → ℝ) (H : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  (2 * ((σ i).length : ℝ) + 1) / (H - t i)

/-- **Expected-rate update of the EM procedure.** For birth times `t` and sampling time `H`, the
rates `θ_i = d_i / (H - t_i)`, `d_i` the length of `σ i`: the E step of the source's EM
procedure (Algorithm 1). They are not the maximizer `mleRates` of the log-likelihood.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.2, Algorithm 1, Eq. 4. -/
noncomputable def emRates (σ : Fin (n + 1) → List (Fin (n + 1))) (t : Fin (n + 1) → ℝ) (H : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  ((σ i).length : ℝ) / (H - t i)

/-- **Likelihood of a subtree.** The product of the factors `cloneFactor (θ i) t h i (σ i)` of
the clones `i` in the subtree of `k`; for `k = 0` it is `likelihood σ θ t h`
(`subtreeLikelihood_zero`). It depends on the times only through their differences and `h - t`. -/
noncomputable def subtreeLikelihood (T : MutationTree n) (σ : Fin (n + 1) → List (Fin (n + 1)))
    (θ t : Fin (n + 1) → ℝ) (h : ℝ) (k : Fin (n + 1)) : ℝ :=
  ∏ i ∈ T.subtree k, cloneFactor (θ i) t h i (σ i)

/-- **Feasible birth times of a subtree.** Times `t` are feasible for the subtree of `k` with
horizon `h` and orderings `σ` when the subtree's root is born at `t_k = 0` and every clone `i` of
the subtree has `0 ≤ t_i ≤ h` and births in the order `σ i`:
`t_i = t_{σ_{i,0}} ≤ t_{σ_{i,1}} ≤ ⋯ ≤ t_{σ_{i,d_i}}`. For `k = 0` these are the constraints
`t_0 = 0`, `0 ≤ t_i ≤ H` of the source. Equal times are allowed; the likelihood vanishes there.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.1, the constraints after Eq. 2. -/
def IsFeasibleFrom (T : MutationTree n) (σ : Fin (n + 1) → List (Fin (n + 1))) (k : Fin (n + 1))
    (t : Fin (n + 1) → ℝ) (h : ℝ) : Prop :=
  t k = 0 ∧ ∀ i ∈ T.subtree k, 0 ≤ t i ∧ t i ≤ h ∧ ∀ p ∈ birthPairs i (σ i), t p.1 ≤ t p.2

/-- **Optimal likelihood of a subtree.** For rates `θ`, a node `k` and a horizon `h`, the
supremum of `subtreeLikelihood T σ θ t h k` over the birth orderings `σ` of `T` and the times `t`
feasible for the subtree of `k` (`IsFeasibleFrom`). For `k = 0`, positive rates and `H > 0`,
`log (optimalLikelihood T θ 0 H)` is the source's `L_{T,θ}(H) = max_{σ,t} L(T | θ, t, H, σ)`.
At `H = 0` every feasible time is `0`, so `optimalLikelihood T θ 0 0 = 0` when the tree has an
edge, and its logarithm is `Real.log 0 = 0` rather than `-∞`. For `h ≥ 0` and positive rates the
set is nonempty and bounded above
(`nonempty_optimalLikelihood_set`, `bddAbove_optimalLikelihood_set`); for `h < 0` no times are
feasible and the value is `sSup ∅ = 0`.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.2, Eq. 5. -/
noncomputable def optimalLikelihood (T : MutationTree n) (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    (h : ℝ) : ℝ :=
  sSup {x | ∃ σ t, IsBirthOrdering T σ ∧ IsFeasibleFrom T σ k t h ∧
    subtreeLikelihood T σ θ t h k = x}

/-- **Optimal solution of a subtree problem.** The birth ordering `σ` of `T` with the times `t`
is optimal for the subtree of `k` with horizon `h`: the times are feasible (`IsFeasibleFrom`) and
the subtree's likelihood equals `optimalLikelihood T θ k h`. -/
def IsOptimalAt (T : MutationTree n) (θ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (h : ℝ)
    (σ : Fin (n + 1) → List (Fin (n + 1))) (t : Fin (n + 1) → ℝ) : Prop :=
  IsBirthOrdering T σ ∧ IsFeasibleFrom T σ k t h ∧
    subtreeLikelihood T σ θ t h k = optimalLikelihood T θ k h

/-- **Root recurrence for optimal orderings.** For an ordering `σ₀ = (σ_{0,1}, …, σ_{0,d})` of the
children of the root and a sampling time `H`, the supremum over the children's birth times
`0 = t_0 ≤ t_{σ_{0,1}} ≤ ⋯ ≤ t_{σ_{0,d}} ≤ H` of the root's factor
`cloneFactor (θ 0) t H 0 σ₀` times the optimal likelihoods `optimalLikelihood T θ k (H - t_k)` of
the subtrees of the children `k`, each with the remaining horizon `H - t_k`. It is the whole
`σ₀`-term of the exact multiplicative recurrence of Lemma 1 (Eq. 6) stated in
`WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted.stable_optimal_orderings`, where
the optimal likelihood of the tree is the maximum of these terms over `σ₀`; the source writes that
recurrence for log-likelihoods, with times rescaled by `H`, up to `≈`.

Source: Tsyvina et al. (2020), PMC7728263, Section 2.2, Lemma 1 (Eq. 6), and Section 2.3,
Eqs. 7–9. -/
noncomputable def rootRecurrence (T : MutationTree n) (θ : Fin (n + 1) → ℝ)
    (σ₀ : List (Fin (n + 1))) (H : ℝ) : ℝ :=
  sSup {x | ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ (∀ p ∈ birthPairs 0 σ₀, t p.1 ≤ t p.2) ∧
    t (σ₀.getLastD 0) ≤ H ∧
    cloneFactor (θ 0) t H 0 σ₀ * ∏ k ∈ T.children 0, optimalLikelihood T θ k (H - t k) = x}

/-! ### The likelihood of one clone -/

private lemma cloneFactor_nil (a : ℝ) (t : Fin (n + 1) → ℝ) (H : ℝ) (i : Fin (n + 1)) :
    cloneFactor a t H i [] = a * exp (-(a * (H - t i))) := by
  simp [cloneFactor, birthPairs]

private lemma cloneFactor_cons (a : ℝ) (t : Fin (n + 1) → ℝ) (H : ℝ) (i c : Fin (n + 1))
    (l : List (Fin (n + 1))) :
    cloneFactor a t H i (c :: l) =
      a ^ 2 * (t c - t i) * exp (-(a * (t c - t i))) * cloneFactor a t H c l := by
  simp only [cloneFactor, birthPairs, List.zip_cons_cons, List.map_cons, List.prod_cons,
    List.getLastD_cons]
  ring

private lemma birthPairs_cons (i c : Fin (n + 1)) (l : List (Fin (n + 1))) :
    birthPairs i (c :: l) = (i, c) :: birthPairs c l := by
  simp [birthPairs]

-- With a positive rate and positive gaps, the factor of a clone is positive and its logarithm is
-- `(2 d + 1) log a + ∑ log gaps + a t_i - a H`.
private lemma cloneFactor_pos_and_log {a : ℝ} (ha : 0 < a) (t : Fin (n + 1) → ℝ) (H : ℝ) :
    ∀ (l : List (Fin (n + 1))) (i : Fin (n + 1)), (∀ p ∈ birthPairs i l, t p.1 < t p.2) →
      0 < cloneFactor a t H i l ∧
      log (cloneFactor a t H i l) = (2 * (l.length : ℝ) + 1) * log a +
        ((birthPairs i l).map fun p => log (t p.2 - t p.1)).sum + a * t i - a * H := by
  intro l
  induction l with
  | nil =>
    intro i _
    rw [cloneFactor_nil]
    refine ⟨by positivity, ?_⟩
    rw [log_mul ha.ne' (exp_pos _).ne', log_exp]
    simp [birthPairs]
    ring
  | cons c l ih =>
    intro i hp
    rw [birthPairs_cons] at hp
    have hic : t i < t c := hp (i, c) (by simp)
    obtain ⟨hpos, hlog⟩ := ih c fun p hp' => hp p (by simp [hp'])
    have hg : 0 < t c - t i := sub_pos.2 hic
    rw [cloneFactor_cons]
    refine ⟨by positivity, ?_⟩
    rw [log_mul (by positivity) hpos.ne', log_mul (by positivity) (exp_pos _).ne', log_exp,
      log_mul (by positivity) hg.ne', log_pow, hlog, birthPairs_cons]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

/-! ### Concavity -/

-- `∑ log` of the gaps along a list of pairs is concave on the times that make every gap positive.
private lemma sum_log_gaps_concave (x y : Fin (n + 1) → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∀ l : List (Fin (n + 1) × Fin (n + 1)), (∀ p ∈ l, x p.1 < x p.2) →
      (∀ p ∈ l, y p.1 < y p.2) →
      a * (l.map fun p => log (x p.2 - x p.1)).sum + b * (l.map fun p => log (y p.2 - y p.1)).sum ≤
        (l.map fun p => log (a * x p.2 + b * y p.2 - (a * x p.1 + b * y p.1))).sum := by
  intro l
  induction l with
  | nil => intros; simp
  | cons p l ih =>
    intro hx hy
    have h := ih (fun q hq => hx q (by simp [hq])) (fun q hq => hy q (by simp [hq]))
    have hpx : 0 < x p.2 - x p.1 := sub_pos.2 (hx p (by simp))
    have hpy : 0 < y p.2 - y p.1 := sub_pos.2 (hy p (by simp))
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hpx) (Set.mem_Ioi.2 hpy) ha hb hab
    simp only [smul_eq_mul] at hc
    have he : a * x p.2 + b * y p.2 - (a * x p.1 + b * y p.1) =
        a * (x p.2 - x p.1) + b * (y p.2 - y p.1) := by ring
    simp only [List.map_cons, List.sum_cons, he]
    nlinarith

/-! ### The rates -/

-- The log-likelihood separates into one term per rate and the log-gap term.
private lemma logLikelihood_eq_sum (σ : Fin (n + 1) → List (Fin (n + 1)))
    (θ t : Fin (n + 1) → ℝ) (H : ℝ) :
    logLikelihood σ θ t H = ∑ i, (θ i * (t i - H) + (2 * ((σ i).length : ℝ) + 1) * log (θ i)) +
      ∑ i, ((birthPairs i (σ i)).map fun p => log (t p.2 - t p.1)).sum := by
  simp only [logLikelihood, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]
  ring

-- For `c > 0` and `s > 0`, `x ↦ -s x + c log x` has the strict maximum `x = c / s` on `x > 0`.
private lemma rate_term_le {c s x : ℝ} (hc : 0 < c) (hs : 0 < s) (hx : 0 < x) :
    x * -s + c * log x ≤ c / s * -s + c * log (c / s) ∧
      (x ≠ c / s → x * -s + c * log x < c / s * -s + c * log (c / s)) := by
  have hr : 0 < x * s / c := by positivity
  have hlog : log (x * s / c) = log x + log s - log c := by
    rw [log_div (by positivity) hc.ne', log_mul hx.ne' hs.ne']
  have hcs : c / s * -s + c * log (c / s) = -c + c * (log c - log s) := by
    rw [log_div hc.ne' hs.ne']; field_simp
  refine ⟨?_, fun hne => ?_⟩
  · have h := log_le_sub_one_of_pos hr
    rw [hlog] at h
    have h2 : c * (log x + log s - log c) ≤ c * (x * s / c - 1) := mul_le_mul_of_nonneg_left h hc.le
    rw [hcs]
    have h3 : c * (x * s / c - 1) = x * s - c := by field_simp
    nlinarith
  · have hne' : x * s / c ≠ 1 := by
      intro h; apply hne; field_simp at h ⊢; linarith
    have h := log_lt_sub_one_of_pos hr hne'
    rw [hlog] at h
    have h2 : c * (log x + log s - log c) < c * (x * s / c - 1) := mul_lt_mul_of_pos_left h hc
    rw [hcs]
    have h3 : c * (x * s / c - 1) = x * s - c := by field_simp
    nlinarith

/-! ### The main theorem -/

/-- **Poisson mutation likelihood on time-resolved mutation trees.** Let `σ` give, for every node
`i` of a mutation tree on `0, …, n`, the list `σ i = (σ_{i,1}, …, σ_{i,d_i})` of its children in
birth order (`σ_{i,0} = i`), let `θ` be the rates, `t` the birth times and `H` the sampling time,
and write `p = likelihood σ θ t H` (Eq. 1) and `L = logLikelihood σ θ t H` (Eq. 2). Then:

1. **Log-likelihood.** If `θ_i > 0` for all `i` and every gap `t_{σ_{i,j}} - t_{σ_{i,j-1}}`,
   `j = 1, …, d_i`, is positive, then `p > 0` and `log p = L`.
2. **Concavity in the times.** For fixed `θ` and `σ`, `(t, H) ↦ L(T | θ, t, H, σ)` is concave on
   the convex set of `(t, H)` whose gaps `t_{σ_{i,j}} - t_{σ_{i,j-1}}` are all positive, so that
   maximizing `L` over `(t, H)` under the linear constraints `t_0 = 0`, `0 ≤ t_i ≤ H` is a convex
   problem.
3. **Rate derivative.** For fixed `t`, `H` and the other rates, `L` as a function of `θ_i = x > 0`
   has derivative `∂L/∂θ_i = t_i - H + (2 d_i + 1) / x`.
4. **Maximum-likelihood rates.** If `t_i < H` for all `i`, the rates
   `θ*_i = (2 d_i + 1) / (H - t_i)` (`mleRates`) are positive, and every other positive rate
   vector `θ ≠ θ*` has `L(T | θ, t, H, σ) < L(T | θ*, t, H, σ)`.
5. **The expected-rate update is not the maximizer.** If `t_i < H` for all `i`, the source's EM
   update `θ_i = d_i / (H - t_i)` (`emRates`, Eq. 4) is smaller than `θ*_i` for every `i`; for a
   clone with `d_i ≥ 1`, replacing `θ*_i` by it, with the other rates at `θ*`, lowers `L` strictly
   (item 4), and for `d_i = 0` it is `0`, outside the positive rates.

Here `d_i` is the length of `σ i`, the out-degree of `i` when `σ` is a birth ordering of the tree
(`IsBirthOrdering.length_eq_card`); items 1–5 hold for any lists `σ`.

Source: V. Tsyvina, A. Zelikovsky, S. Snir and P. Skums, "Inference of mutability landscapes of
tumors from single cell sequencing data", PLoS Computational Biology 16(11) (2020) e1008454,
PMC7728263: Section 2.1, Eqs. 1–2 (item 1), Section 2.2 (the convex problem for fixed `σ` and
`θ`, item 2; Algorithm 1 and Eq. 4, item 5). The derivative of item 3 and the maximizer of item 4
are derived from Eq. 2. -/
theorem poisson_mutation_likelihood (σ : Fin (n + 1) → List (Fin (n + 1)))
    (θ t : Fin (n + 1) → ℝ) (H : ℝ) :
    ((∀ i, 0 < θ i) → (∀ i, ∀ p ∈ birthPairs i (σ i), t p.1 < t p.2) →
      0 < likelihood σ θ t H ∧ log (likelihood σ θ t H) = logLikelihood σ θ t H) ∧
    ConcaveOn ℝ {x : (Fin (n + 1) → ℝ) × ℝ | ∀ i, ∀ p ∈ birthPairs i (σ i), x.1 p.1 < x.1 p.2}
      (fun x => logLikelihood σ θ x.1 x.2) ∧
    (∀ i, ∀ x, 0 < x → HasDerivAt (fun y => logLikelihood σ (Function.update θ i y) t H)
      (t i - H + (2 * ((σ i).length : ℝ) + 1) / x) x) ∧
    ((∀ i, t i < H) → (∀ i, 0 < mleRates σ t H i) ∧
      ((∀ i, 0 < θ i) → θ ≠ mleRates σ t H →
        logLikelihood σ θ t H < logLikelihood σ (mleRates σ t H) t H)) ∧
    ((∀ i, t i < H) → ∀ i, emRates σ t H i < mleRates σ t H i) := by
  refine ⟨fun hθ ht => ?_, ?_, fun i x hx => ?_, fun hH => ?_, fun hH i => ?_⟩
  · -- 1. `log p = L`
    have hi := fun i => cloneFactor_pos_and_log (hθ i) t H (σ i) i (ht i)
    refine ⟨Finset.prod_pos fun i _ => (hi i).1, ?_⟩
    rw [likelihood, log_prod fun i _ => (hi i).1.ne']
    simp only [fun i => (hi i).2, logLikelihood, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_mul]
    ring
  · -- 2. concavity
    refine ⟨?_, fun x hx y hy a b ha hb hab => ?_⟩
    · intro x hx y hy a b ha hb hab i p hp
      have h1 := hx i p hp
      have h2 := hy i p hp
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using h2
      · nlinarith [mul_pos ha' (sub_pos.2 h1), mul_nonneg hb (sub_pos.2 h2).le]
    · have hG : a * ∑ i, ((birthPairs i (σ i)).map fun p => log (x.1 p.2 - x.1 p.1)).sum +
          b * ∑ i, ((birthPairs i (σ i)).map fun p => log (y.1 p.2 - y.1 p.1)).sum ≤
          ∑ i, ((birthPairs i (σ i)).map fun p =>
            log (a * x.1 p.2 + b * y.1 p.2 - (a * x.1 p.1 + b * y.1 p.1))).sum := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ =>
          sum_log_gaps_concave x.1 y.1 ha hb hab _ (hx i) (hy i)
      have h1 : ∑ i, θ i * (a * x.1 i + b * y.1 i) =
          a * ∑ i, θ i * x.1 i + b * ∑ i, θ i * y.1 i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [logLikelihood, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
      set C := ∑ i, (2 * ((σ i).length : ℝ) + 1) * log (θ i)
      have hC : a * C + b * C = C := by rw [← add_mul, hab, one_mul]
      nlinarith
  · -- 3. the rate derivative
    set K := ∑ k, ((birthPairs k (σ k)).map fun p => log (t p.2 - t p.1)).sum
    set A := ∑ k ∈ Finset.univ.erase i,
      (θ k * (t k - H) + (2 * ((σ k).length : ℝ) + 1) * log (θ k))
    have hfun : (fun y => logLikelihood σ (Function.update θ i y) t H) =
        fun y => y * (t i - H) + (2 * ((σ i).length : ℝ) + 1) * log y + (A + K) := by
      funext y
      rw [logLikelihood_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hA : ∑ k ∈ Finset.univ.erase i, (Function.update θ i y k * (t k - H) +
          (2 * ((σ k).length : ℝ) + 1) * log (Function.update θ i y k)) = A :=
        Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hA]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun y => y * (t i - H) + (2 * ((σ i).length : ℝ) + 1) * log y + (A + K))
        (1 * (t i - H) + (2 * ((σ i).length : ℝ) + 1) * x⁻¹) x :=
      (((hasDerivAt_id' x).mul_const (t i - H)).add
        ((hasDerivAt_log hx.ne').const_mul (2 * ((σ i).length : ℝ) + 1))).add_const (A + K)
    exact hd.congr_deriv (by rw [one_mul, div_eq_mul_inv])
  · -- 4. the maximizer
    have hs : ∀ i, 0 < H - t i := fun i => sub_pos.2 (hH i)
    have hc : ∀ i, (0 : ℝ) < 2 * ((σ i).length : ℝ) + 1 := fun i => by positivity
    refine ⟨fun i => div_pos (hc i) (hs i), fun hθ hne => ?_⟩
    rw [logLikelihood_eq_sum, logLikelihood_eq_sum, add_lt_add_iff_right]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have h := (rate_term_le (hc i) (hs i) (hθ i)).1
      simp only [mleRates]
      rw [neg_sub] at h
      linarith
    · have h := (rate_term_le (hc j) (hs j) (hθ j)).2 hj
      simp only [mleRates]
      rw [neg_sub] at h
      linarith
  · -- 5. the EM update
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.2 (hH i))

/-! ### The tree and the optimization problem -/

-- For a birth ordering, `d_i`, the length of `σ i`, is the out-degree of `i`.
theorem IsBirthOrdering.length_eq_card {T : MutationTree n} {σ : Fin (n + 1) → List (Fin (n + 1))}
    (hσ : IsBirthOrdering T σ) (i : Fin (n + 1)) : (σ i).length = (T.children i).card := by
  rw [← List.toFinset_card_of_nodup (hσ i).1]
  congr 1
  ext c
  rw [List.mem_toFinset, (hσ i).2]

-- Every mutation tree has a birth ordering: its children in increasing order.
theorem exists_isBirthOrdering (T : MutationTree n) : ∃ σ, IsBirthOrdering T σ :=
  ⟨fun i => (List.finRange (n + 1)).filter fun c => decide (c ∈ T.children i),
    fun i => ⟨(List.nodup_finRange _).filter _, fun c => by simp⟩⟩

-- The subtree of the root is the whole tree.
theorem MutationTree.subtree_zero (T : MutationTree n) : T.subtree 0 = Finset.univ := by
  ext i
  simp [MutationTree.subtree, T.exists_iterate_parent_eq_zero i]

-- The likelihood of the subtree of the root is the likelihood of the tree.
theorem subtreeLikelihood_zero (T : MutationTree n) (σ : Fin (n + 1) → List (Fin (n + 1)))
    (θ t : Fin (n + 1) → ℝ) (h : ℝ) : subtreeLikelihood T σ θ t h 0 = likelihood σ θ t h := by
  rw [subtreeLikelihood, T.subtree_zero, likelihood]

-- A child of a node of the subtree of `k` is in the subtree of `k`.
private lemma mem_subtree_of_mem_children {T : MutationTree n} {k i c : Fin (n + 1)}
    (hi : i ∈ T.subtree k) (hc : c ∈ T.children i) : c ∈ T.subtree k := by
  classical
  simp only [MutationTree.subtree, MutationTree.children, Finset.mem_filter, Finset.mem_univ,
    true_and] at hi hc ⊢
  obtain ⟨m, hm⟩ := hi
  exact ⟨m + 1, by rw [Function.iterate_succ_apply, hc.2, hm]⟩

-- `u e^{-u} ≤ 1`.
private lemma mul_exp_neg_le_one (u : ℝ) : u * exp (-u) ≤ 1 := by
  have h1 : u ≤ exp u := by linarith [add_one_le_exp u]
  calc u * exp (-u) ≤ exp u * exp (-u) := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

-- With a nonnegative rate, nonnegative gaps and last birth before `H`, the factor of a clone
-- lies in `[0, a ^ (d + 1)]`.
private lemma cloneFactor_mem_Icc {a : ℝ} (ha : 0 ≤ a) (t : Fin (n + 1) → ℝ) (H : ℝ) :
    ∀ (l : List (Fin (n + 1))) (i : Fin (n + 1)), (∀ p ∈ birthPairs i l, t p.1 ≤ t p.2) →
      t (l.getLastD i) ≤ H →
      0 ≤ cloneFactor a t H i l ∧ cloneFactor a t H i l ≤ a ^ (l.length + 1) := by
  intro l
  induction l with
  | nil =>
    intro i _ hH
    rw [cloneFactor_nil]
    refine ⟨by positivity, ?_⟩
    have : exp (-(a * (H - t i))) ≤ 1 :=
      exp_le_one_iff.2 (by simp only [List.getLastD_nil] at hH; nlinarith)
    simpa using mul_le_of_le_one_right ha this
  | cons c l ih =>
    intro i hp hH
    rw [birthPairs_cons] at hp
    have hg : 0 ≤ t c - t i := sub_nonneg.2 (hp (i, c) (by simp))
    rw [List.getLastD_cons] at hH
    obtain ⟨h0, h1⟩ := ih c (fun p hp' => hp p (by simp [hp'])) hH
    rw [cloneFactor_cons]
    have hf0 : 0 ≤ a ^ 2 * (t c - t i) * exp (-(a * (t c - t i))) := by positivity
    have hf1 : a ^ 2 * (t c - t i) * exp (-(a * (t c - t i))) ≤ a := by
      have := mul_exp_neg_le_one (a * (t c - t i))
      calc a ^ 2 * (t c - t i) * exp (-(a * (t c - t i)))
          = a * ((a * (t c - t i)) * exp (-(a * (t c - t i)))) := by ring
        _ ≤ a * 1 := mul_le_mul_of_nonneg_left this ha
        _ = a := mul_one a
    refine ⟨mul_nonneg hf0 h0, ?_⟩
    calc a ^ 2 * (t c - t i) * exp (-(a * (t c - t i))) * cloneFactor a t H c l
        ≤ a * a ^ (l.length + 1) := mul_le_mul hf1 h1 h0 ha
      _ = a ^ ((c :: l).length + 1) := by simp [pow_succ]; ring

-- The set whose supremum is `optimalLikelihood T θ k h` is bounded above when the rates are
-- nonnegative: by `∏_{i ∈ T_k} θ_i ^ (d_i + 1)`.
theorem bddAbove_optimalLikelihood_set (T : MutationTree n) {θ : Fin (n + 1) → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (k : Fin (n + 1)) (h : ℝ) :
    BddAbove {x | ∃ σ t, IsBirthOrdering T σ ∧ IsFeasibleFrom T σ k t h ∧
      subtreeLikelihood T σ θ t h k = x} := by
  refine ⟨∏ i ∈ T.subtree k, θ i ^ ((T.children i).card + 1), ?_⟩
  rintro x ⟨σ, t, hσ, ⟨-, hfeas⟩, rfl⟩
  have hlast : ∀ i ∈ T.subtree k, t ((σ i).getLastD i) ≤ h := by
    intro i hi
    rcases List.eq_nil_or_concat (σ i) with he | ⟨l, c, he⟩
    · rw [he, List.getLastD_nil]; exact (hfeas i hi).2.1
    · have hc : c ∈ T.children i := ((hσ i).2 c).1 (by rw [he]; simp)
      rw [he, List.concat_eq_append, List.getLastD_concat]
      exact (hfeas _ (mem_subtree_of_mem_children hi hc)).2.1
  apply Finset.prod_le_prod₀
  · exact fun i hi => (cloneFactor_mem_Icc (hθ i) t h (σ i) i (hfeas i hi).2.2 (hlast i hi)).1
  · intro i hi
    rw [← hσ.length_eq_card i]
    exact (cloneFactor_mem_Icc (hθ i) t h (σ i) i (hfeas i hi).2.2 (hlast i hi)).2

-- For `h ≥ 0` the set whose supremum is `optimalLikelihood T θ k h` is nonempty: all times `0`.
theorem nonempty_optimalLikelihood_set (T : MutationTree n) (θ : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) {h : ℝ} (hh : 0 ≤ h) :
    {x | ∃ σ t, IsBirthOrdering T σ ∧ IsFeasibleFrom T σ k t h ∧
      subtreeLikelihood T σ θ t h k = x}.Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isBirthOrdering T
  exact ⟨_, σ, fun _ => 0, hσ, ⟨rfl, fun i _ => ⟨le_rfl, hh, fun _ _ => le_rfl⟩⟩, rfl⟩

end Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood
