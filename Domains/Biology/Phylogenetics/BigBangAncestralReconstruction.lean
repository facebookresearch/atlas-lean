/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.DownstreamDisjointness
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Big bang and the one-state boundary of ancestral reconstruction

We give the finite trees by their leaf addresses. Their common root is the empty word,
vertices are prefixes of leaves, and appending a child label traverses a unit edge.
Restricting to a subset of the tips retains the union of their root paths. The example has
one persistent tip `[0]` and adds tips `[1, k]` behind a common first edge. This separates
the nontrivial-state hypothesis from identifiability or positivity of transition entries.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.RootReconstruction
open scoped Topology

namespace Phylogenetics.AncestralReconstruction

/-- For finite sets `T n` of tip addresses, require that the number of distinct prefixes of
length at most `⌈s⌉₊` obtained by truncating the tips tends to infinity for every real `s > 0`.
For prefix-free tip sets representing unit-edge trees, this counts the leaves of the cut tree:
the first `⌈s⌉₊` labels identify the cut point, and shorter leaves remain leaves.
Sources: Ho and Dinh, *When can we reconstruct the ancestral state? A unified theory*,
Theor. Popul. Biol. 148 (2022), Definition 1 (specialized to unit edges), arXiv:2111.07445. -/
def UnitEdgeBigBang (T : ℕ → Finset (List ℕ)) : Prop :=
  ∀ s : ℝ, 0 < s → Tendsto (fun n => ((T n).image (List.take ⌈s⌉₊)).card) atTop atTop

/-- At stage `n` the tip addresses are `[0]` and `[1, i]` for `0 ≤ i < n`, with unit edges.
The stage index starts at zero, so this is the tree with `n + 1` leaves.
Sources: Example constructed here using the rooted-tree and truncation conventions of
Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2 and Definition 1. -/
def forkTips (n : ℕ) : Finset (List ℕ) :=
  insert [0] ((Finset.range n).image fun i => [1, i])

private theorem mem_forkTips {n : ℕ} {p : List ℕ} :
    p ∈ forkTips n ↔ p = [0] ∨ ∃ i < n, [1, i] = p := by
  simp [forkTips]

/-- Each tree in the unit-edge fork family restricts to every earlier tree on its old tips;
it has exactly `n + 1` tips at stage `n`, each of depth at most two. Within any stage no tip
is a proper prefix of another.
Sources: Derived here for the example `forkTips`, using Fan and Roch, Electron. J. Probab.
23 (2018), §1.1, Definition 2 (restriction to old leaves). -/
theorem forkTips_geometry : Monotone forkTips ∧ ∀ n,
    (forkTips n).card = n + 1 ∧ (∀ p ∈ forkTips n, p.length ≤ 2) ∧
      ∀ p ∈ forkTips n, ∀ q ∈ forkTips n, p.IsPrefix q → p = q := by
  constructor
  · intro n m h p hp
    rcases mem_forkTips.mp hp with e | ⟨i, hi, e⟩
    · exact mem_forkTips.mpr (.inl e)
    · exact mem_forkTips.mpr (.inr ⟨i, lt_of_lt_of_le hi h, e⟩)
  intro n
  have hinj : Function.Injective (fun i : ℕ => [1, i]) := by
    intro i j hij
    simpa using hij
  refine ⟨?_, ?_, ?_⟩
  · rw [forkTips, Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  · intro p hp
    rcases mem_forkTips.mp hp with rfl | ⟨i, -, rfl⟩ <;> simp
  · intro p hp q hq h
    rcases mem_forkTips.mp hp with rfl | ⟨i, -, rfl⟩ <;>
      rcases mem_forkTips.mp hq with rfl | ⟨j, -, rfl⟩ <;>
      simp_all [List.cons_prefix_cons]

/-- The unit-edge fork trees do not satisfy the big bang condition: at depth one all tips are
represented by `[0]` or `[1]`, irrespective of how many leaves have been added.
Sources: Derived here using Ho and Dinh, Theor. Popul. Biol. 148 (2022), Definition 1. -/
theorem not_unitEdgeBigBang_forkTips : ¬ UnitEdgeBigBang forkTips := by
  intro h
  obtain ⟨n, -, hn⟩ := exists_le_of_tendsto_atTop (h 1 zero_lt_one) 0 3
  rw [Nat.ceil_one] at hn
  have hsub : (forkTips n).image (List.take 1) ⊆ ({[0], [1]} : Finset (List ℕ)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rcases mem_forkTips.mp hq with rfl | ⟨i, -, rfl⟩ <;> simp
  have hle := Finset.card_le_card hsub
  have htwo : ({[0], [1]} : Finset (List ℕ)).card = 2 := by decide
  omega

/-- The zero generator on a singleton is a rate matrix whose transition-row map is injective
at every nonnegative time. The only ordered pair of states has positive transition probability
at some positive time (take `t = 1`).
Sources: Derived here from Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2, “Discrete models”. -/
theorem isRegularDiscrete_singleton : IsRegularDiscrete (0 : Matrix Unit Unit ℝ) := by
  refine ⟨⟨fun _ => by simp, fun _ => by simp⟩, fun _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
  intro i j
  obtain rfl := Subsingleton.elim i j
  exact ⟨1, zero_lt_one, by simp [ctmcTransition]⟩

/-- On the nested, bounded-height fork family with the regular one-state chain, reconstruction
succeeds in probability for every root despite failure of the big bang condition. The leaf law
is concentrated on the unique configuration; the estimator is measurable and does not receive
the root as input. This is only the single-state boundary case, not a claim about chains with
two or more states.
Sources: Boundary case derived here from Ho and Dinh, Theor. Popul. Biol. 148 (2022), §2 and
Theorem 1; cf. the downstream-disjointness alternative of Fan and Roch (2018), Theorem 1(a). -/
theorem singleton_consistent_without_bigBang :
    IsRegularDiscrete (0 : Matrix Unit Unit ℝ) ∧ ¬ UnitEdgeBigBang forkTips ∧
      ∃ F : (n : ℕ) → (↥(forkTips n) → Unit) → Unit,
        (∀ n, Measurable (F n)) ∧ ∀ root : Unit,
          Tendsto (fun n => (Measure.dirac (fun _ : ↥(forkTips n) => root))
            {y | F n y = root}) atTop (𝓝 1) := by
  refine ⟨isRegularDiscrete_singleton, not_unitEdgeBigBang_forkTips, fun _ _ => (),
    fun _ => measurable_const, ?_⟩
  intro root
  cases root
  simp

end Phylogenetics.AncestralReconstruction
