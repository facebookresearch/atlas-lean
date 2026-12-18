/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.RelationalTransducerNetwork

/-!
# Tests for relational transducer networks

The input is a unary relation `S`, and there are no message or memory relations, so no fact is
ever sent and every configuration of a run is the initial one.

* A network with the two nodes `0` and `1`, and a horizontal partition of the input
  `{S(5), S(7)}` that gives `S(5)` to node `0` and `S(7)` to node `1`.
* The transducer that copies its input to its output: heartbeat transitions taken in turn by the
  two nodes form a fair run, whose output is `{(5), (7)}`.
* The copying transducer distributedly computes the identity query, so it is consistent on every
  network and network-topology independent; it is oblivious, coordination-free, and an
  `L`-transducer for the language of the queries that ignore the system relations.
* The transducer that outputs its node's identifier is not oblivious and not network-topology
  independent: on the one-node networks `{0}` and `{1}` its fair runs output `{(0)}` and `{(1)}`.
-/

@[expose] public section

namespace Cslib.Distributed.RelationalTransducer.Tests

open AsyncMessagePassing Transducer Filter

/-- One unary input relation, no message or memory relation, output arity one. -/
def copySchema : TransducerSchema.{0} :=
  ⟨Unit, Empty, Empty, fun _ => 1, Empty.elim, Empty.elim, 1⟩

instance : DecidableEq copySchema.In := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq copySchema.Msg := inferInstanceAs (DecidableEq Empty)
instance : DecidableEq copySchema.Mem := inferInstanceAs (DecidableEq Empty)
instance : Fintype copySchema.Msg := inferInstanceAs (Fintype Empty)
instance : Fintype copySchema.Mem := inferInstanceAs (Fintype Empty)
instance : IsEmpty copySchema.Msg := inferInstanceAs (IsEmpty Empty)
instance : IsEmpty copySchema.Mem := inferInstanceAs (IsEmpty Empty)

/-- The input relation `S`. -/
def relS : copySchema.In := ()

/-- The fact `S(a)`. -/
def inFact (a : ℕ) : FactOver copySchema.inArity ℕ := ⟨relS, fun _ => a⟩

theorem outArity_eq : copySchema.outArity = copySchema.inArity relS := rfl

/-- The output tuple read as a tuple of the input relation `S`. -/
def asInput (t : Fin copySchema.outArity → ℕ) : Fin (copySchema.inArity relS) → ℕ :=
  t ∘ Fin.cast outArity_eq.symm

theorem asInput_injective : Function.Injective asInput := fun t₁ t₂ h => by
  funext i
  simpa [asInput] using congrFun h (Fin.cast outArity_eq i)

/-- The transducer that outputs the tuples of its input relation. -/
noncomputable def copy : Transducer copySchema ℕ where
  snd R := isEmptyElim R
  ins R := isEmptyElim R
  del R := isEmptyElim R
  out J := J.preimage (fun t => Sum.inl ⟨relS, asInput t⟩) <|
    Set.injOn_of_injective fun _ _ h => asInput_injective <| by simpa using h

/-- The transducer that outputs its node's identifier: the tuples `(a)` with `Id(a)`. -/
noncomputable def whoAmI : Transducer copySchema ℕ where
  snd R := isEmptyElim R
  ins R := isEmptyElim R
  del R := isEmptyElim R
  out J := (J.preimage (fun a => Sum.inr (Sum.inl (SysRel.id, a))) <|
    Set.injOn_of_injective fun _ _ h => by simpa using h).image fun a _ => a

theorem mem_copy_out {J : Finset (CombinedFact copySchema ℕ)} {t : Fin copySchema.outArity → ℕ} :
    t ∈ copy.out J ↔ (Sum.inl ⟨relS, asInput t⟩ : CombinedFact copySchema ℕ) ∈ J := by
  simp [copy]

theorem mem_whoAmI_out {J : Finset (CombinedFact copySchema ℕ)}
    {t : Fin copySchema.outArity → ℕ} :
    t ∈ whoAmI.out J ↔
      ∃ a, (Sum.inr (Sum.inl (SysRel.id, a)) : CombinedFact copySchema ℕ) ∈ J ∧
        (fun _ => a) = t := by
  simp [whoAmI]

/-! ### Runs with no message and no memory relation -/

section NoMessages

variable (T : Transducer copySchema ℕ) (N : Network ℕ)
  (H : N.nodes → Finset (FactOver copySchema.inArity ℕ))

private theorem multiset_eq_zero {α : Type*} [IsEmpty α] (s : Multiset α) : s = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x _ => isEmptyElim x

/-- The initial configuration on `H`: node `v` holds the input facts `H v` and no memory fact,
and no channel holds a fact. -/
def initConfig : Config N.nodes (LocalState copySchema ℕ) (FactOver copySchema.msgArity ℕ) :=
  ⟨fun v => ⟨H v, ∅⟩, fun _ _ => 0⟩

/-- Every event leaves the initial configuration unchanged. -/
theorem applyEvent_initConfig (e : Event N.nodes (FactOver copySchema.msgArity ℕ)) :
    (T.protocol N H).applyEvent (initConfig N H) e = initConfig N H := by
  ext1
  · funext v
    simp only [Protocol.applyEvent, Function.update_apply]
    split_ifs with hv
    · subst hv
      ext1
      · rfl
      · exact (Finset.eq_empty_of_isEmpty _).trans (Finset.eq_empty_of_isEmpty _).symm
    · rfl
  · funext i j
    exact multiset_eq_zero _

theorem tr_initConfig (e : Event N.nodes (FactOver copySchema.msgArity ℕ)) :
    (T.protocol N H).lts.Tr (initConfig N H) e (initConfig N H) :=
  ⟨fun _ => by
    rw [multiset_eq_zero (Multiset.map Prod.snd _)]
    exact Multiset.zero_le _, (applyEvent_initConfig T N H e).symm⟩

/-- In every infinite execution, every configuration is the initial one. -/
theorem config_eq_initConfig
    {Cs : ωSequence (Config N.nodes (LocalState copySchema ℕ) (FactOver copySchema.msgArity ℕ))}
    {φs : ωSequence (Event N.nodes (FactOver copySchema.msgArity ℕ))}
    (h : (T.protocol N H).IsInfiniteExecution Cs φs) (n : ℕ) : Cs n = initConfig N H := by
  induction n with
  | zero =>
    ext1
    · funext v
      exact h.1.1 v
    · funext i j
      exact h.1.2 i j
  | succ n ih => rw [(h.2 n).2, ih, applyEvent_initConfig]

theorem stepOutput_eq
    {Cs : ωSequence (Config N.nodes (LocalState copySchema ℕ) (FactOver copySchema.msgArity ℕ))}
    {φs : ωSequence (Event N.nodes (FactOver copySchema.msgArity ℕ))}
    (hC : ∀ n, Cs n = initConfig N H) (n : ℕ) :
    T.stepOutput N Cs φs n =
      T.out (localInstance N.nodes (φs n).proc ⟨H (φs n).proc, ∅⟩
        ((φs n).delivered.map Prod.snd).toFinset) := by
  simp only [stepOutput, localStep, hC n]
  rfl

/-- Heartbeat transitions taken by the nodes in the order `sched`, which names every node at
arbitrarily late steps, form a fair run. -/
theorem isFairRun_of_sched (sched : ℕ → N.nodes) (hsched : ∀ v n, ∃ m, n ≤ m ∧ sched m = v) :
    T.IsFairRun N H ⟨fun _ => initConfig N H⟩ ⟨fun n => ⟨sched n, 0⟩⟩ := by
  refine ⟨⟨⟨⟨⟨fun v => rfl, fun _ _ => rfl⟩, fun n => tr_initConfig T N H _⟩, fun v => ?_⟩,
    fun n i j m hm => absurd hm (Multiset.notMem_zero m)⟩, fun n => by simp⟩
  refine Filter.frequently_atTop.mpr fun n => ?_
  obtain ⟨m, hnm, hm⟩ := hsched v n
  exact ⟨m, hnm, hm, rfl⟩

end NoMessages

/-! ### A two-node network -/

/-- The network with the two nodes `0` and `1`, joined by an edge. -/
def twoNodes : Network ℕ where
  nodes := {0, 1}
  graph := ⊤
  connected := by
    have : Nonempty ({0, 1} : Finset ℕ) := ⟨⟨0, by simp⟩⟩
    exact SimpleGraph.connected_top

/-- The node `0`. -/
def node0 : twoNodes.nodes := ⟨0, by simp [twoNodes]⟩

/-- The node `1`. -/
def node1 : twoNodes.nodes := ⟨1, by simp [twoNodes]⟩

/-- The input instance `{S(5), S(7)}`. -/
def input57 : Finset (FactOver copySchema.inArity ℕ) := {inFact 5, inFact 7}

/-- The horizontal partition giving `S(5)` to node `0` and `S(7)` to node `1`. -/
def split57 (v : twoNodes.nodes) : Finset (FactOver copySchema.inArity ℕ) :=
  if (v : ℕ) = 0 then {inFact 5} else {inFact 7}

theorem isHorizontalPartition_split57 : IsHorizontalPartition twoNodes input57 split57 := by
  refine ⟨fun v => ?_, fun f hf => ?_⟩
  · unfold split57 input57
    split_ifs <;> simp
  · simp only [input57, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨node0, by simp [split57, node0]⟩
    · exact ⟨node1, by simp [split57, node1]⟩

/-- The nodes take turns. -/
def alternate (n : ℕ) : twoNodes.nodes := if n % 2 = 0 then node0 else node1

theorem alternate_hits (v : twoNodes.nodes) (n : ℕ) : ∃ m, n ≤ m ∧ alternate m = v := by
  obtain ⟨x, hx⟩ := v
  have hx' : x = 0 ∨ x = 1 := by simpa [twoNodes] using hx
  rcases hx' with rfl | rfl
  · exact ⟨2 * n, by omega, by simp [alternate, node0]⟩
  · exact ⟨2 * n + 1, by omega, by simp [alternate, node1]⟩

/-! ### The copying transducer -/

/-- The copying transducer distributedly computes the identity query on the input relation. -/
theorem copy_distributedlyComputes :
    copy.DistributedlyComputes fun I => {t | (⟨relS, asInput t⟩ : FactOver _ ℕ) ∈ I} := by
  intro N I H Cs φs hH hfair
  have hC := config_eq_initConfig copy N H hfair.1.1.1
  ext t
  simp only [runOutput, Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq,
    stepOutput_eq copy N H hC, mem_copy_out, mem_localInstance_input]
  constructor
  · rintro ⟨n, hn⟩
    exact hH.1 _ hn
  · intro ht
    obtain ⟨v, hv⟩ := hH.2 _ ht
    obtain ⟨n, -, hn, -⟩ := Filter.frequently_atTop.mp (hfair.1.1.2 v) 0
    exact ⟨n, by rw [hn]; exact hv⟩

/-- Heartbeats taken in turn by the two nodes form a fair run of the copying transducer on the
partition of `{S(5), S(7)}`, and its output is `{(5), (7)}`. -/
example :
    copy.IsFairRun twoNodes split57 ⟨fun _ => initConfig twoNodes split57⟩
        ⟨fun n => ⟨alternate n, 0⟩⟩ ∧
      copy.runOutput twoNodes ⟨fun _ => initConfig twoNodes split57⟩
        ⟨fun n => ⟨alternate n, 0⟩⟩ = {fun _ => 5, fun _ => 7} := by
  have hfair := isFairRun_of_sched copy twoNodes split57 alternate alternate_hits
  refine ⟨hfair, ?_⟩
  rw [copy_distributedlyComputes twoNodes input57 split57 _ _ isHorizontalPartition_split57 hfair]
  ext t
  have key (a : ℕ) : (⟨relS, asInput t⟩ : FactOver copySchema.inArity ℕ) = inFact a ↔
      t = fun _ => a := by
    rw [inFact, Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨fun h => asInput_injective h.2, fun h => ⟨rfl, h ▸ rfl⟩⟩
  simp only [input57, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff, key]

example : copy.IsNetworkTopologyIndependent := ⟨_, copy_distributedlyComputes⟩

example : copy.IsConsistent twoNodes := by
  intro I H H' Cs Cs' φs φs' hH hH' hρ hρ'
  rw [copy_distributedlyComputes _ _ _ _ _ hH hρ, copy_distributedlyComputes _ _ _ _ _ hH' hρ']

theorem copy_out_dropSystem (J : Finset (CombinedFact copySchema ℕ)) :
    copy.out J = copy.out (dropSystem J) := by
  ext t
  simp [mem_copy_out]

example : copy.IsOblivious := fun J =>
  ⟨fun R => isEmptyElim R, fun R => isEmptyElim R, fun R => isEmptyElim R, copy_out_dropSystem J⟩

/-- The copying transducer is an `L`-transducer for the language of the queries that ignore the
system relations. -/
example : copy.IsLTransducer fun _ => {q | ∀ J, q J = q (dropSystem J)} :=
  ⟨fun R => isEmptyElim R, fun R => isEmptyElim R, fun R => isEmptyElim R, copy_out_dropSystem⟩

/-- The copying transducer is coordination-free: with the whole input at every node, the first
heartbeat already outputs the answer. -/
example : copy.IsCoordinationFree := by
  refine ⟨_, copy_distributedlyComputes, fun N I => ?_⟩
  obtain ⟨v₀⟩ := N.connected.nonempty
  have hrun : copy.IsRun N (fun _ => I) ⟨fun _ => initConfig N fun _ => I⟩ ⟨fun _ => ⟨v₀, 0⟩⟩ :=
    ⟨⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun _ => tr_initConfig copy N _ _⟩, fun _ => by simp⟩
  have hC : ∀ n, (⟨fun _ => initConfig N fun _ => I⟩ : ωSequence _) n =
      initConfig N fun _ => I := fun _ => rfl
  refine ⟨fun _ => I, _, _, 0, ⟨fun _ => subset_rfl, fun f hf => ⟨v₀, hf⟩⟩, hrun,
    fun _ _ => rfl, ?_, ?_⟩
  · ext t
    simp only [runOutput, Set.mem_iUnion, Finset.mem_coe, stepOutput_eq copy N _ hC, exists_prop]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨0, le_rfl, hn⟩
    · rintro ⟨n, -, hn⟩
      exact ⟨n, hn⟩
  · ext t
    simp only [runOutput, Set.mem_iUnion, Finset.mem_coe, stepOutput_eq copy N _ hC,
      mem_copy_out, mem_localInstance_input, Set.mem_ofPred_eq, exists_const]

/-! ### The transducer that outputs its node's identifier -/

example : ¬ whoAmI.IsOblivious := by
  intro h
  have hout := (h {Sum.inr (Sum.inl (SysRel.id, 0))}).2.2.2
  have h0 : (fun _ => 0) ∈ whoAmI.out {Sum.inr (Sum.inl (SysRel.id, 0))} := by
    simp [mem_whoAmI_out]
  rw [hout] at h0
  simp [mem_whoAmI_out] at h0

/-- The network with the single node `a`. -/
def single (a : ℕ) : Network ℕ where
  nodes := {a}
  graph := ⊤
  connected := by
    have : Nonempty ({a} : Finset ℕ) := ⟨⟨a, by simp⟩⟩
    exact SimpleGraph.connected_top

/-- On the network with the single node `a`, with no input, the fair run of heartbeats outputs
`{(a)}`. -/
theorem whoAmI_single (a : ℕ) :
    whoAmI.IsFairRun (single a) (fun _ => ∅) ⟨fun _ => initConfig (single a) fun _ => ∅⟩
        ⟨fun _ => ⟨⟨a, by simp [single]⟩, 0⟩⟩ ∧
      whoAmI.runOutput (single a) ⟨fun _ => initConfig (single a) fun _ => ∅⟩
        ⟨fun _ => ⟨⟨a, by simp [single]⟩, 0⟩⟩ = {fun _ => a} := by
  refine ⟨isFairRun_of_sched whoAmI (single a) _ _ fun v n => ⟨n, le_rfl, ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := v
    have : x = a := by simpa [single] using hx
    subst this
    rfl
  · have hC : ∀ n, (⟨fun _ => initConfig (single a) fun _ => ∅⟩ : ωSequence _) n =
        initConfig (single a) fun _ => ∅ := fun _ => rfl
    ext t
    simp only [runOutput, Set.mem_iUnion, Finset.mem_coe, stepOutput_eq whoAmI (single a) _ hC,
      mem_whoAmI_out, mem_localInstance_id, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, b, hb, rfl⟩
      subst hb
      rfl
    · rintro rfl
      exact ⟨0, a, rfl, rfl⟩

/-- The output of the transducer that outputs its node's identifier depends on the network, so it
is not network-topology independent. -/
example : ¬ whoAmI.IsNetworkTopologyIndependent := by
  rintro ⟨Q, hQ⟩
  have hpart (a : ℕ) :
      IsHorizontalPartition (single a) (∅ : Finset (FactOver copySchema.inArity ℕ)) fun _ => ∅ :=
    ⟨fun _ => subset_rfl, fun f hf => absurd hf (Finset.notMem_empty f)⟩
  have h0 := hQ _ _ _ _ _ (hpart 0) (whoAmI_single 0).1
  have h1 := hQ _ _ _ _ _ (hpart 1) (whoAmI_single 1).1
  rw [(whoAmI_single 0).2] at h0
  rw [(whoAmI_single 1).2, ← h0] at h1
  have := congrFun (Set.singleton_eq_singleton_iff.mp h1) ⟨0, by simp [copySchema]⟩
  simp at this

end Cslib.Distributed.RelationalTransducer.Tests
