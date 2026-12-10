/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.Combinatorics.SimpleGraph.HIndexCoreness
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Asynchronous H-index updating converges to coreness

The degree-initialized asynchronous H-index process stabilizes under a schedule that chooses
every vertex infinitely often. Its final vector is a fixed point and equals coreness. The proof
uses decreasing values, finiteness, fairness, and lower and upper bounds from graph cores.

## References

* L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, "The H-index of a network node and its
  relation to degree and coreness", Nature Communications 7 (2016) 10168, Theorem 2 with
  asynchronous updating Eq. (4) (proof in Methods, "Proof of Theorem 2"),
  https://doi.org/10.1038/ncomms10168, PMCID: PMC4729922.
-/

@[expose] public section

namespace WantedExt.Biology.AsynchronousHIndexCorenessWanted

/-- **Asynchronous H-index process.** For a finite simple graph `G` and a schedule `σ : ℕ → V`,
`asynchronousHIndex G σ n` is the vector of values after `n` asynchronous updates: it starts
from the degrees, and step `n` replaces only the value at the scheduled vertex `σ n` by the
H-operator (`Finset.hIndex`) applied to the current values of its neighbours. All other
vertices keep their values.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168,
asynchronous updating Eq. (4). -/
noncomputable def asynchronousHIndex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V) : ℕ → V → ℕ
  | 0 => fun i => G.degree i
  | n + 1 => Function.update (asynchronousHIndex G σ n) (σ n)
      ((G.neighborFinset (σ n)).hIndex
        fun j => (asynchronousHIndex G σ n j : ℝ))

private theorem asynchronousHIndex_supersolution
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V) (n : ℕ) :
    ∀ i, (G.neighborFinset i).hIndex
      (fun j => (asynchronousHIndex G σ n j : ℝ)) ≤ asynchronousHIndex G σ n i := by
  induction n with
  | zero =>
    intro i
    exact Finset.hIndex_le_card
  | succ n ih =>
    have hstep : asynchronousHIndex G σ (n + 1) ≤ asynchronousHIndex G σ n := by
      rw [asynchronousHIndex]
      exact update_le_self_iff.mpr (ih (σ n))
    intro i
    have hmono : (G.neighborFinset i).hIndex
        (fun j => (asynchronousHIndex G σ (n + 1) j : ℝ)) ≤
        (G.neighborFinset i).hIndex (fun j => (asynchronousHIndex G σ n j : ℝ)) :=
      Finset.hIndex_mono fun j _ => Nat.cast_le.mpr (hstep j)
    by_cases hi : i = σ n
    · subst i
      simpa only [asynchronousHIndex, Function.update_self] using hmono
    · exact hmono.trans (by
        simpa only [asynchronousHIndex, Function.update_of_ne hi] using ih i)

private theorem le_asynchronousHIndex_of_mem_kCore
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V) (n : ℕ)
    {k : ℕ} {i : V} (hi : i ∈ G.kCore k) : k ≤ asynchronousHIndex G σ n i := by
  classical
  induction n generalizing i with
  | zero => exact SimpleGraph.le_degree_of_mem_kCore hi
  | succ n ih =>
    by_cases heq : i = σ n
    · subst i
      simp only [asynchronousHIndex, Function.update_self]
      refine Finset.le_hIndex_of_subset
        (t := {j ∈ G.neighborFinset (σ n) | j ∈ G.kCore k})
        (Finset.filter_subset _ _) ?_ fun j hj => Nat.cast_le.mpr (ih (Finset.mem_filter.mp hj).2)
      refine (SimpleGraph.le_ncard_neighborSet_inter_kCore hi).trans_eq ?_
      rw [← Set.ncard_coe_finset, Finset.coe_filter, ← Set.sep_mem_eq]
      simp [SimpleGraph.mem_neighborFinset]
    · simpa only [asynchronousHIndex, Function.update_of_ne heq] using ih hi

private theorem fixedPoint_le_coreness
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℕ)
    (hfix : ∀ i, (G.neighborFinset i).hIndex (fun j => (g j : ℝ)) = g i) (i : V) :
    g i ≤ G.coreness i := by
  classical
  rw [SimpleGraph.le_coreness_iff]
  refine SimpleGraph.subset_kCore (S := {j | g i ≤ g j}) (fun j hj => ?_) (le_refl (g i))
  have hcount : g j ≤ ((G.neighborFinset j).filter (fun l => (g j : ℝ) ≤ (g l : ℝ))).card := by
    rw [← Finset.le_hIndex_iff, hfix j]
  refine hj.trans (hcount.trans ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun l hl => ?_
  simp only [Finset.coe_filter, SimpleGraph.mem_neighborFinset, Nat.cast_le] at hl
  exact ⟨hl.1, hj.trans hl.2⟩

/-- **Asynchronous H-index updating converges to coreness (Lü, Zhou, Zhang and Stanley).** Let `G`
be a finite simple graph with `H` the H-operator (`Finset.hIndex`), starting from the degrees. At
each step a schedule `σ` chooses one vertex and replaces its value by `H` applied to the current
values of its neighbours (`asynchronousHIndex`). If every vertex is chosen infinitely often, then
after finitely many steps the process stabilizes to a state in which no update changes any value,
and that steady state equals the coreness (`SimpleGraph.coreness`) at every vertex. `Fintype V` is
the finiteness hypothesis of the source; `DecidableEq V` and `DecidableRel G.Adj` are decidability
instances with no mathematical content.

Source: L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, "The H-index of a network node and its
relation to degree and coreness", Nature Communications 7 (2016) 10168, Theorem 2 with
asynchronous updating Eq. (4) (proof in Methods, "Proof of Theorem 2"),
https://doi.org/10.1038/ncomms10168, PMCID: PMC4729922. -/
public theorem asynchronousHIndex_eventually_eq_coreness
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℕ → V)
    (hfair : ∀ i, ∃ᶠ n in Filter.atTop, σ n = i) :
    ∃ N, (∀ n ≥ N, asynchronousHIndex G σ n = asynchronousHIndex G σ N) ∧
      (∀ i, (G.neighborFinset i).hIndex
        (fun j => (asynchronousHIndex G σ N j : ℝ)) = asynchronousHIndex G σ N i) ∧
      ∀ i, asynchronousHIndex G σ N i = G.coreness i
 := by
  have hanti (i : V) : Antitone (asynchronousHIndex G σ · i) := by
    apply antitone_nat_of_succ_le
    intro n
    have hstep : asynchronousHIndex G σ (n + 1) ≤ asynchronousHIndex G σ n := by
      rw [asynchronousHIndex]
      exact update_le_self_iff.mpr (asynchronousHIndex_supersolution G σ n (σ n))
    exact hstep i
  choose M hM using fun i => WellFoundedLT.antitone_chain_condition (hanti i)
  let N := Finset.univ.sup M
  have hstable (n : ℕ) (hn : N ≤ n) :
      asynchronousHIndex G σ n = asynchronousHIndex G σ N := by
    funext i
    have hi : M i ≤ N := Finset.le_sup (Finset.mem_univ i)
    rw [← hM i n (hi.trans hn), ← hM i N hi]
  have hfix (i : V) : (G.neighborFinset i).hIndex
      (fun j => (asynchronousHIndex G σ N j : ℝ)) = asynchronousHIndex G σ N i := by
    obtain ⟨n, hn, hni⟩ := Filter.frequently_atTop.mp (hfair i) N
    have heq := congrFun (hstable (n + 1) (hn.trans (Nat.le_succ n))) i
    rw [asynchronousHIndex, hni, Function.update_self, hstable n hn] at heq
    exact heq
  refine ⟨N, hstable, hfix, fun i => le_antisymm ?_ ?_⟩
  · exact fixedPoint_le_coreness G (asynchronousHIndex G σ N) hfix i
  · exact le_asynchronousHIndex_of_mem_kCore G σ N (G.mem_kCore_coreness i)

end WantedExt.Biology.AsynchronousHIndexCorenessWanted
