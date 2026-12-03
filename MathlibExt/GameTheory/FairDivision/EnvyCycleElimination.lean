/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-! # Envy-cycle elimination for monotone bundle valuations

A partial allocation assigns each good either to an agent or to no one. A valuation may depend
on the whole bundle; it need not be a sum of individual good values. Give a new good to an
unenvied agent, rotating bundles along envy cycles first if there is no such agent.

This is a variant of the procedure of Lipton, Markakis, Mossel and Saberi, *On Approximately
Fair Allocations of Indivisible Goods* (EC 2004), Theorem 2.1 and Lemma 2.2: we stop clearing
as soon as a source exists and use an observer-specific marginal bound. For EF1 with general
valuations, see Plaut and Roughgarden, *Almost Envy-Freeness with General Valuations*
(SIAM Journal on Discrete Mathematics, 2020). The finite source-or-cycle argument reuses the
additive development by representing the current bundle values as a matrix, without
restricting the original valuations to be additive.
-/

public section

namespace MathlibExt.GameTheory.FairDivision.EnvyCycleElimination

open Indivisible (bundle)

variable {ι γ : Type*} [Fintype γ] [DecidableEq ι]

/-- An agent envies another if it strictly prefers that agent's bundle to its own. -/
def Envy (v : ι → Finset γ → ℝ) (A : γ → Option ι) (i j : ι) : Prop :=
  v i (bundle A (some i)) < v i (bundle A (some j))

/-- A source of the envy graph is an agent whom nobody envies. -/
def IsSource (v : ι → Finset γ → ℝ) (A : γ → Option ι) (j : ι) : Prop :=
  ∀ i, ¬ Envy v A i j

/-- A partial allocation is EF1 if removing one good from any nonempty bundle can make
that bundle no more valuable to an observer than the observer's own bundle. -/
def IsEF1 [DecidableEq γ] (v : ι → Finset γ → ℝ) (A : γ → Option ι) : Prop :=
  ∀ i j, (bundle A (some j)).Nonempty →
    ∃ g ∈ bundle A (some j), v i ((bundle A (some j)).erase g) ≤ v i (bundle A (some i))

/-- EF1 expressed using a witness good in each nonempty compared bundle. -/
theorem isEF1_iff [DecidableEq γ] {v : ι → Finset γ → ℝ} {A : γ → Option ι} :
    IsEF1 v A ↔ ∀ i j, (bundle A (some j)).Nonempty →
      ∃ g ∈ bundle A (some j), v i ((bundle A (some j)).erase g) ≤ v i (bundle A (some i)) := by
  simp only [IsEF1]

/-- Assign one good to an agent, leaving the owners of all other goods unchanged. -/
def give [DecidableEq γ] (A : γ → Option ι) (g : γ) (i : ι) : γ → Option ι :=
  Function.update A g (some i)

omit [Fintype γ] [DecidableEq ι] in
/-- Giving a good changes its owner and preserves every other owner. -/
theorem give_apply [DecidableEq γ] (A : γ → Option ι) (g x : γ) (i : ι) :
    give A g i x = if x = g then some i else A x := by
  by_cases h : x = g <;> simp [give, h]

/-- The permutation `σ` names the donor of each new bundle; unallocated goods are unchanged. -/
def reassign (A : γ → Option ι) (σ : Equiv.Perm ι) : γ → Option ι :=
  fun g => (A g).map σ.symm

omit [Fintype γ] [DecidableEq ι] in
/-- A good is still unallocated after the bundles are reassigned exactly if it was unallocated. -/
@[simp] theorem reassign_eq_none_iff (A : γ → Option ι) (σ : Equiv.Perm ι) (g : γ) :
    reassign A σ g = none ↔ A g = none := by
  cases h : A g <;> simp [reassign, h]

private theorem mem_bundle {κ : Type*} [DecidableEq κ] (A : γ → κ) (i : κ) (g : γ) :
    g ∈ bundle A i ↔ A g = i := by simp [Indivisible.bundle]

/-- After reassignment, an agent receives exactly the old bundle of its donor. -/
@[simp] theorem bundle_reassign (A : γ → Option ι) (σ : Equiv.Perm ι) (i : ι) :
    bundle (reassign A σ) (some i) = bundle A (some (σ i)) := by
  ext g
  rw [mem_bundle, mem_bundle]
  cases h : A g <;> simp [reassign, h, Equiv.symm_apply_eq]

/-- Giving an unallocated good to `i` inserts that good into `i`'s bundle. -/
theorem bundle_give_self [DecidableEq γ] (A : γ → Option ι) (g : γ) (i : ι)
    (h : A g = none) : bundle (give A g i) (some i) = insert g (bundle A (some i)) := by
  ext x
  rw [mem_bundle, Finset.mem_insert, mem_bundle, give_apply]
  by_cases hx : x = g <;> simp [hx, h]

/-- Giving an unallocated good to a different agent does not change `j`'s bundle. -/
theorem bundle_give_of_ne [DecidableEq γ] (A : γ → Option ι) (g : γ) {i j : ι}
    (h : A g = none) (hij : i ≠ j) : bundle (give A g i) (some j) = bundle A (some j) := by
  ext x
  rw [mem_bundle, mem_bundle, give_apply]
  by_cases hx : x = g <;> simp [hx, h, hij]

/-- Giving a new good to a source preserves EF1 for monotone bundle valuations. -/
theorem isEF1_give [DecidableEq γ] {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    {g : γ} {i : ι} (hm : ∀ j, Monotone (v j)) (h : IsEF1 v A)
    (hg : A g = none) (hi : IsSource v A i) : IsEF1 v (give A g i) := by
  have monoOwn (k : ι) : v k (bundle A (some k)) ≤ v k (bundle (give A g i) (some k)) := by
    by_cases e : i = k
    · subst k
      rw [bundle_give_self A g i hg]
      exact hm i (Finset.subset_insert _ _)
    · rw [bundle_give_of_ne A g hg e]
  intro k j hj
  by_cases e : i = j
  · subst j
    rw [bundle_give_self A g i hg]
    have hn : g ∉ bundle A (some i) := by simp [mem_bundle, hg]
    refine ⟨g, Finset.mem_insert_self _ _, ?_⟩
    rw [Finset.erase_insert hn]
    exact (le_of_not_gt (hi k)).trans (monoOwn k)
  · rw [bundle_give_of_ne A g hg e] at hj ⊢
    obtain ⟨x, hx, hval⟩ := h k j hj
    exact ⟨x, hx, hval.trans (monoOwn k)⟩

/-- An explicit directed envy cycle, with wraparound indexing and distinct agents. -/
structure Cycle (v : ι → Finset γ → ℝ) (A : γ → Option ι) where
  length : ℕ
  two_le : 2 ≤ length
  agent : ZMod length → ι
  injective : Function.Injective agent
  envy_next : ∀ t, Envy v A (agent t) (agent (t + 1))

/-- The donor permutation of a cycle maps each participant to its successor and fixes
all other agents. -/
noncomputable def Cycle.donor {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (c : Cycle v A) : Equiv.Perm ι := by
  classical
  let shift : Equiv.Perm (ZMod c.length) :=
    ⟨(· + 1), (· - 1), fun t => add_sub_cancel_right t 1, fun t => sub_add_cancel t 1⟩
  exact shift.extendDomain (Equiv.ofInjective c.agent c.injective)

/-- The donor permutation sends a cycle participant to its successor. Applying
`bundle_reassign` then gives the successor's old bundle to that participant. -/
theorem Cycle.donor_agent {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (c : Cycle v A) (t : ZMod c.length) : c.donor (c.agent t) = c.agent (t + 1) := by
  classical
  unfold Cycle.donor
  simpa only [Equiv.ofInjective_apply, Equiv.coe_fn_mk] using
    Equiv.Perm.extendDomain_apply_image
      (e := (⟨(· + 1), (· - 1), fun x => add_sub_cancel_right x 1,
        fun x => sub_add_cancel x 1⟩ : Equiv.Perm (ZMod c.length)))
      (Equiv.ofInjective c.agent c.injective) t

/-- The donor permutation fixes an agent outside the cycle, so `bundle_reassign` leaves
that agent's bundle unchanged. -/
theorem Cycle.donor_off {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (c : Cycle v A) {i : ι} (hi : i ∉ Set.range c.agent) : c.donor i = i := by
  classical
  unfold Cycle.donor
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hi

/-- Reassigning the bundles along a cycle weakly improves each agent's own valuation. -/
theorem Cycle.value_le {v : ι → Finset γ → ℝ} {A : γ → Option ι} (c : Cycle v A) (i : ι) :
    v i (bundle A (some i)) ≤ v i (bundle (reassign A c.donor) (some i)) := by
  rw [bundle_reassign]
  by_cases hi : i ∈ Set.range c.agent
  · obtain ⟨t, rfl⟩ := hi
    rw [c.donor_agent]
    exact le_of_lt (c.envy_next t)
  · rw [c.donor_off hi]

/-- Cycle rotations preserve EF1 by permuting the comparison bundles and weakly improving
all agents' own values. -/
theorem Cycle.isEF1_reassign [DecidableEq γ] {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (c : Cycle v A) (h : IsEF1 v A) : IsEF1 v (reassign A c.donor) := by
  intro i j hj
  rw [bundle_reassign] at hj ⊢
  obtain ⟨g, hg, hv⟩ := h i (c.donor j) hj
  exact ⟨g, hg, hv.trans (c.value_le i)⟩

/-- The directed envy edges of a partial allocation. -/
noncomputable def envyEdges [Fintype ι] (v : ι → Finset γ → ℝ) (A : γ → Option ι) :
    Finset (ι × ι) := by
  classical
  exact Finset.univ.filter (fun p => Envy v A p.1 p.2)

/-- An ordered pair is an edge exactly when the first agent envies the second. -/
@[simp] theorem mem_envyEdges [Fintype ι] {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    {p : ι × ι} : p ∈ envyEdges v A ↔ Envy v A p.1 p.2 := by
  classical
  simp [envyEdges]

/-- With `n` agents, the envy graph is loopless and has at most `n * (n - 1)` edges. -/
theorem card_envyEdges_le [Fintype ι] (v : ι → Finset γ → ℝ) (A : γ → Option ι) :
    (envyEdges v A).card ≤ Fintype.card ι * (Fintype.card ι - 1) := by
  classical
  calc
    _ ≤ (Finset.univ : Finset ι).offDiag.card := Finset.card_le_card fun p hp => by
      obtain ⟨i, j⟩ := p
      have h := mem_envyEdges.mp hp
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun e => by
        change i = j at e
        subst j
        exact (lt_irrefl _ h)⟩
    _ = _ := by simp only [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib,
      Nat.mul_one]

/-- The number of envy edges strictly decreases in a cycle rotation.
Map each new target to its old donor. All mapped edges were present before, but the old edge
from a participant to its own donor is missing, since it would have to come from a self-edge. -/
theorem Cycle.card_envyEdges_lt [Fintype ι] {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (c : Cycle v A) : (envyEdges v (reassign A c.donor)).card < (envyEdges v A).card := by
  classical
  let e : (ι × ι) ↪ (ι × ι) := (Equiv.prodCongr (Equiv.refl ι) c.donor).toEmbedding
  rw [← Finset.card_map e]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
    apply mem_envyEdges.mpr
    have h : v t.1 (bundle (reassign A c.donor) (some t.1)) <
        v t.1 (bundle (reassign A c.donor) (some t.2)) := mem_envyEdges.mp ht
    change v t.1 (bundle A (some t.1)) < v t.1 (bundle A (some (c.donor t.2)))
    calc
      _ ≤ v t.1 (bundle (reassign A c.donor) (some t.1)) := c.value_le _
      _ < v t.1 (bundle (reassign A c.donor) (some t.2)) := h
      _ = _ := congrArg (v t.1) (bundle_reassign A c.donor t.2)
  · intro he
    let i := c.agent (0 : ZMod c.length)
    have hi : (i, c.donor i) ∈ envyEdges v A := by
      apply mem_envyEdges.mpr
      exact (c.donor_agent 0).symm ▸ c.envy_next 0
    obtain ⟨t, ht, ht'⟩ := Finset.mem_map.mp (he ▸ hi)
    change (t.1, c.donor t.2) = (i, c.donor i) at ht'
    have h1 := congrArg Prod.fst ht'
    have h2 := c.donor.injective (congrArg Prod.snd ht')
    have hn := mem_envyEdges.mp ht
    rw [show t = (i, i) from Prod.ext h1 h2] at hn
    exact lt_irrefl _ hn

/-- A finite nonempty agent set has either a source or a directed envy cycle. -/
theorem exists_source_or_cycle [Finite ι] [Nonempty ι] (v : ι → Finset γ → ℝ)
    (A : γ → Option ι) : (∃ i, IsSource v A i) ∨ Nonempty (Cycle v A) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let w (i j : ι) := v i (bundle A (some j))
  have hb (i : ι) : bundle (id : ι → ι) i = {i} := by
    ext j
    simp [mem_bundle]
  have he (i j : ι) : Indivisible.Envy w id i j ↔ Envy v A i j := by
    simp only [Indivisible.Envy, Indivisible.value, hb, Indivisible.bundleValue_singleton,
      Envy, w]
  by_cases h : Indivisible.HasEnvyCycle w id
  · obtain ⟨m, c, hm, hc, hr⟩ := h
    exact Or.inr ⟨⟨m, hm, c, hc, fun t => (he _ _).mp (hr t)⟩⟩
  · obtain ⟨i, hi⟩ := Indivisible.exists_source_of_acyclic w id h
    exact Or.inl ⟨i, fun j hj => hi j ((he j i).mpr hj)⟩

/-- A sequence of envy-cycle rotations stopping at the first allocation with a source.
The natural number index counts just the rotations. -/
inductive Clears (v : ι → Finset γ → ℝ) : (γ → Option ι) → (γ → Option ι) → ℕ → Prop
  | stopped (A) (h : ∃ i, IsSource v A i) : Clears v A A 0
  | rotate {A B n} (h : ¬ ∃ i, IsSource v A i) (c : Cycle v A)
      (tail : Clears v (reassign A c.donor) B n) : Clears v A B (n + 1)

/-- For a finite, nonempty set of agents, some sequence of envy-cycle rotations reaches an
allocation with a source. Each rotation strictly decreases the number of envy edges. -/
theorem exists_clears [Finite ι] [Nonempty ι] (v : ι → Finset γ → ℝ) (A : γ → Option ι) :
    ∃ B n, Clears v A B n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have go (k : ℕ) : ∀ A, (envyEdges v A).card = k → ∃ B n, Clears v A B n := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A hk
      by_cases hs : ∃ i, IsSource v A i
      · exact ⟨A, 0, .stopped A hs⟩
      · obtain ⟨c⟩ := (exists_source_or_cycle v A).resolve_left hs
        have hlt := c.card_envyEdges_lt
        rw [hk] at hlt
        obtain ⟨B, n, h⟩ := ih _ hlt _ rfl
        exact ⟨B, n + 1, .rotate hs c h⟩
  exact go _ A rfl

/-- Clearing ends at an unenvied recipient without changing which goods are unallocated.
It preserves EF1, and each rotation uses at least one unit of the initial envy-edge budget. -/
theorem Clears.spec [Fintype ι] [DecidableEq γ] {v : ι → Finset γ → ℝ}
    {A B : γ → Option ι} {n : ℕ} (h : Clears v A B n) :
    (∃ i, IsSource v B i) ∧ (∀ g, B g = none ↔ A g = none) ∧
      (IsEF1 v A → IsEF1 v B) ∧ n + (envyEdges v B).card ≤ (envyEdges v A).card := by
  induction h with
  | stopped A h => exact ⟨h, fun _ => Iff.rfl, id, by simp⟩
  | @rotate A B n _ c _ ih =>
    obtain ⟨hs, hg, he, hb⟩ := ih
    refine ⟨hs, fun g => (hg g).trans (reassign_eq_none_iff _ _ _),
      fun hv => he (c.isEF1_reassign hv), ?_⟩
    have hlt := c.card_envyEdges_lt
    omega

/-- The envy comparison can be read directly from the two bundle values. -/
theorem envy_iff {v : ι → Finset γ → ℝ} {A : γ → Option ι} {i j : ι} :
    Envy v A i j ↔ v i (bundle A (some i)) < v i (bundle A (some j)) := by
  simp only [Envy]

/-- Nobody strictly prefers an unenvied agent's bundle to their own. -/
theorem isSource_iff {v : ι → Finset γ → ℝ} {A : γ → Option ι} {j : ι} :
    IsSource v A j ↔ ∀ i, v i (bundle A (some j)) ≤ v i (bundle A (some i)) := by
  simp only [IsSource, envy_iff, not_lt]

/-- Every agent is a source in the empty allocation because every bundle is empty. -/
theorem isSource_empty (v : ι → Finset γ → ℝ) (i : ι) :
    IsSource v (fun _ => none) i := by
  apply isSource_iff.mpr
  have hb (j : ι) : bundle (fun _ : γ => (none : Option ι)) (some j) = ∅ := by
    ext g
    simp [mem_bundle]
  intro j
  simp only [hb, le_refl]

/-- A run assigns the goods in the supplied order. Before assigning the next good, it
clears cycles until a source is available and then gives the good to that source.
The index counts only the cycle rotations, not the assignments. -/
inductive Run [DecidableEq γ] (v : ι → Finset γ → ℝ) :
    List γ → (γ → Option ι) → (γ → Option ι) → ℕ → Prop
  | nil (A) : Run v [] A A 0
  | cons {g gs A C B i r s} (clear : Clears v A C r) (source : IsSource v C i)
      (fresh : C g = none) (tail : Run v gs (give C g i) B s) : Run v (g :: gs) A B (r + s)

/-- For a finite, nonempty set of agents, the procedure can run on any ordered list of
distinct, currently unallocated goods. -/
theorem exists_run [Finite ι] [Nonempty ι] [DecidableEq γ] (v : ι → Finset γ → ℝ)
    (goods : List γ) (A : γ → Option ι) (ht : goods.Nodup)
    (hf : ∀ g ∈ goods, A g = none) : ∃ B n, Run v goods A B n := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  induction goods generalizing A with
  | nil => exact ⟨A, 0, .nil A⟩
  | cons g gs ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp ht
    obtain ⟨C, r, hc⟩ := exists_clears v A
    obtain ⟨⟨i, hi⟩, hu, _, _⟩ := hc.spec
    have hg := (hu g).mpr (hf g List.mem_cons_self)
    have htail (x : γ) (hx : x ∈ gs) : give C g i x = none := by
      have hne : x ≠ g := fun he => hnot (he ▸ hx)
      rw [give_apply, ite_eq_right hne, hu x]
      exact hf x (List.mem_cons_of_mem _ hx)
    obtain ⟨B, s, hs⟩ := ih (give C g i) hnd htail
    exact ⟨B, r + s, .cons hc hi hg hs⟩

/-- A transition of the envy-cycle elimination procedure. The state contains the remaining
list and the current allocation. With a good still to assign, either rotate a cycle when
there is no source, or give the first fresh good to a source and remove it from the list. -/
inductive Step [DecidableEq γ] (v : ι → Finset γ → ℝ) :
    List γ × (γ → Option ι) → List γ × (γ → Option ι) → Prop
  | rotate {g gs A} (h : ¬ ∃ i, IsSource v A i) (c : Cycle v A) :
      Step v (g :: gs, A) (g :: gs, reassign A c.donor)
  | assign {g gs A i} (source : IsSource v A i) (fresh : A g = none) :
      Step v (g :: gs, A) (gs, give A g i)

/-- With finitely many agents, the reverse step relation is well founded. Each rotation
strictly decreases the edge count, while an assignment reduces the number of remaining goods.
Thus no sequence of legal decisions can continue indefinitely. -/
theorem step_wellFounded [Finite ι] [DecidableEq γ] (v : ι → Finset γ → ℝ) :
    WellFounded (fun next current => Step v current next) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let cap := Fintype.card ι * (Fintype.card ι - 1)
  let weight (s : List γ × (γ → Option ι)) := s.1.length * (cap + 1) + (envyEdges v s.2).card
  refine Subrelation.wf (r := InvImage (fun a b : ℕ => a < b) weight) ?_
    (InvImage.wf weight Nat.lt_wfRel.wf)
  intro next current h
  change weight next < weight current
  cases h with
  | rotate _ c => exact Nat.add_lt_add_left c.card_envyEdges_lt _
  | @assign g gs A i _ _ =>
    have hcap : (envyEdges v (give A g i)).card ≤ cap := card_envyEdges_le v _
    change gs.length * (cap + 1) + (envyEdges v (give A g i)).card <
      (g :: gs).length * (cap + 1) + (envyEdges v A).card
    rw [List.length_cons, Nat.succ_mul]
    omega

private theorem Step.pending [DecidableEq γ] {v : ι → Finset γ → ℝ}
    {s t : List γ × (γ → Option ι)} (h : Step v s t) (hn : s.1.Nodup)
    (hf : ∀ g ∈ s.1, s.2 g = none) : t.1.Nodup ∧ ∀ g ∈ t.1, t.2 g = none := by
  cases h with
  | rotate _ c =>
    exact ⟨hn, fun x hx => (reassign_eq_none_iff _ _ _).mpr (hf x hx)⟩
  | @assign g gs A i _ _ =>
    obtain ⟨hnot, hgs⟩ := List.nodup_cons.mp hn
    refine ⟨hgs, fun x hx => ?_⟩
    have hne : x ≠ g := fun e => hnot (e ▸ hx)
    change give A g i x = none
    rw [give_apply, ite_eq_right hne]
    exact hf x (List.mem_cons_of_mem _ hx)

private theorem exists_step [Finite ι] [Nonempty ι] [DecidableEq γ]
    (v : ι → Finset γ → ℝ) (g : γ) (gs : List γ) (A : γ → Option ι) (hf : A g = none) :
    ∃ t, Step v (g :: gs, A) t := by
  classical
  by_cases h : ∃ i, IsSource v A i
  · obtain ⟨i, hi⟩ := h
    exact ⟨_, .assign hi hf⟩
  · obtain ⟨c⟩ := (exists_source_or_cycle v A).resolve_left h
    exact ⟨_, .rotate h c⟩

/-- With monotone bundle valuations, a run from an EF1 allocation ends at an EF1 allocation.
The unallocated goods are exactly those unallocated initially and not in the supplied order.
The run uses at most `goods.length * (n * (n - 1))` rotations in total, where `n` is the number
of agents. -/
theorem Run.spec [Fintype ι] [DecidableEq γ] {v : ι → Finset γ → ℝ}
    {A B : γ → Option ι} {r : ℕ} {goods : List γ} (run : Run v goods A B r)
    (hm : ∀ i, Monotone (v i)) (hA : IsEF1 v A) :
    IsEF1 v B ∧ (∀ x, B x = none ↔ A x = none ∧ x ∉ goods) ∧
      r ≤ goods.length * (Fintype.card ι * (Fintype.card ι - 1)) := by
  induction run with
  | nil A => exact ⟨hA, fun _ => by simp, by simp⟩
  | @cons g gs A C B i r s hc hi hg _ ih =>
    obtain ⟨_, hu, he, hb⟩ := hc.spec
    obtain ⟨hf, hz, hs⟩ := ih (isEF1_give hm (he hA) hg hi)
    refine ⟨hf, ?_, ?_⟩
    · intro x
      rw [hz x, give_apply]
      by_cases hx : x = g
      · simp [hx]
      · simp [hx, hu x]
    · have hcap := card_envyEdges_le v A
      rw [List.length_cons, Nat.succ_mul]
      omega

private noncomputable def marginalValues [DecidableEq γ] (u : Finset γ → ℝ) : Finset ℝ := by
  classical
  exact insert 0 ((Finset.univ ×ˢ (Finset.univ : Finset γ).powerset).image
    (fun (p : γ × Finset γ) => u (insert p.1 p.2) - u p.2))

/-- The maximum of zero and the gains `u (insert g s) - u s` over all goods `g` and bundles
`s`. In particular, the value is zero when there are no goods. -/
noncomputable def maximumMarginal [DecidableEq γ] (u : Finset γ → ℝ) : ℝ := by
  classical
  have h : (marginalValues u).Nonempty := ⟨0, by simp [marginalValues]⟩
  exact (marginalValues u).max' h

/-- Adding a single good to any bundle gains at most the maximum marginal value. -/
theorem marginal_le_maximum [DecidableEq γ] (u : Finset γ → ℝ) (g : γ) (s : Finset γ) :
    u (insert g s) - u s ≤ maximumMarginal u := by
  classical
  unfold maximumMarginal
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨(g, s), Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩

private theorem maximumMarginal_nonneg [DecidableEq γ] (u : Finset γ → ℝ) :
    0 ≤ maximumMarginal u := by
  classical
  unfold maximumMarginal
  exact Finset.le_max' _ _ (by simp [marginalValues])

/-- The maximum marginal is at most `c` exactly when `c` bounds zero and every one-good gain. -/
theorem maximumMarginal_le_iff [DecidableEq γ] (u : Finset γ → ℝ) {c : ℝ} :
    maximumMarginal u ≤ c ↔ 0 ≤ c ∧ ∀ g s, u (insert g s) - u s ≤ c := by
  constructor
  · intro h
    exact ⟨(maximumMarginal_nonneg u).trans h, fun g s => (marginal_le_maximum u g s).trans h⟩
  · rintro ⟨h₀, h⟩
    classical
    unfold maximumMarginal
    apply Finset.max'_le
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact h₀
    obtain ⟨⟨g, s⟩, _, rfl⟩ := Finset.mem_image.mp hy
    exact h g s

/-- For monotone valuations, the envy gap in an EF1 allocation is at most the
observer's maximum one-good marginal value. -/
theorem envy_gap_le_maximum [DecidableEq γ] {v : ι → Finset γ → ℝ} {A : γ → Option ι}
    (hm : ∀ i, Monotone (v i)) (h : IsEF1 v A) (i j : ι) :
    v i (bundle A (some j)) - v i (bundle A (some i)) ≤ maximumMarginal (v i) := by
  by_cases hn : (bundle A (some j)).Nonempty
  · obtain ⟨g, hg, hv⟩ := h i j hn
    calc
      _ ≤ v i (bundle A (some j)) - v i ((bundle A (some j)).erase g) :=
        sub_le_sub_left hv _
      _ ≤ _ := by
        simpa only [Finset.insert_erase hg] using
          marginal_le_maximum (v i) g ((bundle A (some j)).erase g)
  · have hb : bundle A (some j) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hi : v i (bundle A (some j)) ≤ v i (bundle A (some i)) :=
      hm i (hb.symm ▸ Finset.empty_subset _)
    exact (sub_nonpos.mpr hi).trans (maximumMarginal_nonneg (v i))

/-- Every run from the empty allocation on a list containing each good exactly once is
complete and EF1 for monotone valuations. With `m` goods and `n` agents it uses at most
`m * n * (n - 1)` rotations; each envy gap is bounded by the observer's maximum marginal. -/
theorem Run.complete_spec [Fintype ι] [DecidableEq γ] {v : ι → Finset γ → ℝ}
    {goods : List γ} {A : γ → Option ι} {k : ℕ} (hr : Run v goods (fun _ => none) A k)
    (hm : ∀ i, Monotone (v i)) (hn : goods.Nodup) (ha : ∀ g, g ∈ goods) :
    (∀ g, ∃ i, A g = some i) ∧ IsEF1 v A ∧
      k ≤ Fintype.card γ * Fintype.card ι * (Fintype.card ι - 1) ∧
      ∀ i j, v i (bundle A (some j)) - v i (bundle A (some i)) ≤ maximumMarginal (v i) := by
  have hEmpty : IsEF1 v (fun _ => none) := by
    intro _ i h
    obtain ⟨g, hg⟩ := h
    simp [mem_bundle] at hg
  obtain ⟨h, hx, hk⟩ := hr.spec hm hEmpty
  have hf (g : γ) : ∃ i, A g = some i := by
    cases e : A g with
    | none => exact False.elim ((hx g).mp e |>.2 (ha g))
    | some i => exact ⟨i, rfl⟩
  have ht : goods.toFinset = Finset.univ := Finset.eq_univ_of_forall fun g =>
    List.mem_toFinset.mpr (ha g)
  have hlen : goods.length = Fintype.card γ := by
    rw [← List.toFinset_card_of_nodup hn, ht, Finset.card_univ]
  refine ⟨hf, h, ?_, envy_gap_le_maximum hm h⟩
  simpa only [hlen, Nat.mul_assoc] using hk

/-- For a finite, nonempty set of agents with monotone bundle valuations, any listing of the
`m` goods admits a complete EF1 run. With `n` agents, the run uses at most `m * n * (n - 1)`
rotations, and every envy gap is bounded by the observer's maximum one-good marginal value. -/
theorem envyCycleElimination [Fintype ι] [Nonempty ι] [DecidableEq γ]
    (v : ι → Finset γ → ℝ) (hm : ∀ i, Monotone (v i))
    (goods : List γ) (hn : goods.Nodup) (ha : ∀ g, g ∈ goods) :
    ∃ A k, Run v goods (fun _ => none) A k ∧ (∀ g, ∃ i, A g = some i) ∧
      IsEF1 v A ∧ k ≤ Fintype.card γ * Fintype.card ι * (Fintype.card ι - 1) ∧
      ∀ i j, v i (bundle A (some j)) - v i (bundle A (some i)) ≤ maximumMarginal (v i) := by
  obtain ⟨A, k, hr⟩ := exists_run v goods (fun _ => none) hn (fun _ _ => rfl)
  exact ⟨A, k, hr, hr.complete_spec hm hn ha⟩

private theorem run_of_finished_path [DecidableEq γ] {v : ι → Finset γ → ℝ}
    {s : List γ × (γ → Option ι)} {B : γ → Option ι}
    (h : Relation.ReflTransGen (Step v) s ([], B)) : ∃ k, Run v s.1 s.2 B k := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .nil B⟩
  | head step _ ih =>
    obtain ⟨_, hr⟩ := ih
    cases step with
    | rotate hs c =>
      cases hr with
      | cons clear source fresh tail => exact ⟨_, .cons (.rotate hs c clear) source fresh tail⟩
    | assign hs hf => exact ⟨_, .cons (.stopped _ ⟨_, hs⟩) hs hf hr⟩

/-- For finite, nonempty agents with monotone bundle valuations, start with no assigned good
and list each of the `m` goods once. Arbitrary legal choices of sources and cycles cannot
continue forever, and any maximal finite sequence exhausts the list and gives a complete run.
A complete run exists. Every complete run yields a complete EF1 allocation, uses at most
`m * n * (n - 1)` rotations for `n` agents, and bounds each envy gap by the observer's
maximum one-good marginal. -/
theorem envyCycleElimination_allRuns [Fintype ι] [Nonempty ι] [DecidableEq γ]
    (v : ι → Finset γ → ℝ) (hm : ∀ i, Monotone (v i))
    (goods : List γ) (hn : goods.Nodup) (ha : ∀ g, g ∈ goods) :
    WellFounded (fun next current => Step v current next) ∧
      (∀ s : List γ × (γ → Option ι),
        Relation.ReflTransGen (Step v) (goods, fun _ => none) s →
        (∀ t, ¬ Step v s t) → s.1 = [] ∧ ∃ k, Run v goods (fun _ => none) s.2 k) ∧
      (∃ A k, Run v goods (fun _ => none) A k) ∧
      ∀ A k, Run v goods (fun _ => none) A k → (∀ g, ∃ i, A g = some i) ∧
        IsEF1 v A ∧ k ≤ Fintype.card γ * Fintype.card ι * (Fintype.card ι - 1) ∧
        ∀ i j, v i (bundle A (some j)) - v i (bundle A (some i)) ≤ maximumMarginal (v i) := by
  refine ⟨step_wellFounded v, ?_, exists_run v goods (fun _ => none) hn (fun _ _ => rfl),
    fun _ _ hr => hr.complete_spec hm hn ha⟩
  intro s path
  have hpending : s.1.Nodup ∧ ∀ g ∈ s.1, s.2 g = none := by
    induction path with
    | refl => exact ⟨hn, fun _ _ => rfl⟩
    | tail _ step ih => exact step.pending ih.1 ih.2
  intro hmax
  have hdone : s.1 = [] := by
    obtain ⟨remaining, allocation⟩ := s
    cases remaining with
    | nil => rfl
    | cons g gs =>
      obtain ⟨t, ht⟩ := exists_step v g gs allocation (hpending.2 g List.mem_cons_self)
      exact (hmax t ht).elim
  have heq : s = ([], s.2) := Prod.ext hdone rfl
  refine ⟨hdone, ?_⟩
  obtain ⟨k, hk⟩ := run_of_finished_path (heq ▸ path)
  exact ⟨k, hk⟩

end MathlibExt.GameTheory.FairDivision.EnvyCycleElimination
