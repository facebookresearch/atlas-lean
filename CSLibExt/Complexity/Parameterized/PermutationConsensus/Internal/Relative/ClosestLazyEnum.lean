/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyEnumControl
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2Callable

@[expose] public section

/-! # Local and host correctness of the lazy pattern enumeration -/

namespace Cslib.Complexity.ClosestLazyEnum

open Cslib.Complexity.Internal
open Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch
open DepthFirst.Typed (encodeOutcome frames_length_le)

set_option autoImplicit false

/- Reachable enumeration nodes use one unit of fuel per unassigned slot. -/
def Valid {k : ℕ} (a : PatternNode k k) : Prop := (freeSlots a.2).card = a.1 ∧ a.1 ≤ k

/- A zero-fuel reachable row is a length-`k` list of real labels, possibly with repetitions. -/
theorem complete_shape {k : ℕ} (p : Partial k k) (h : Valid (0, p)) :
    ∃ row : List (Fin k), row.length = k ∧ packedSlots p = row.map Fin.val := by
  have hs (i : Fin k) : (p i).isSome := by
    cases he : p i with
    | some a => rfl
    | none =>
      have hh := Finset.card_pos.mpr ⟨i, (mem_freeSlots p i).mpr he⟩
      rw [h.1] at hh
      contradiction
  let f (i : Fin k) := (p i).get (hs i)
  refine ⟨List.ofFn f, List.length_ofFn, ?_⟩
  rw [packedSlots, List.map_ofFn]
  congr 1
  funext i
  cases he : p i with
  | none =>
    have hi := hs i
    simp [he] at hi
  | some x => simp [f, he]

private theorem children_valid {k : ℕ} {leaf : Partial k k → Bool} {a : PatternNode k k}
    {cs : List (PatternNode k k)} (ha : Valid a) (h : enumClassify leaf a = .children cs) :
    cs.length ≤ k * k ∧ ∀ b ∈ cs, Valid b := by
  obtain ⟨f, p⟩ := a
  cases f with
  | zero => cases he : leaf p <;> simp [enumClassify, he] at h
  | succ f =>
    obtain rfl := DepthFirst.Typed.Outcome.children.inj h.symm
    refine ⟨by simpa only [List.length_map] using length_enumChoices_le p, ?_⟩
    intro b hb
    obtain ⟨⟨i, v⟩, hi, rfl⟩ := List.mem_map.mp hb
    have hd := enumChoices_size p i v hi
    exact ⟨by rw [ha.1] at hd; simpa using hd, Nat.le_of_succ_le ha.2⟩

private theorem framed_le {k : ℕ} (ctx : List Bool) {cs : List (PatternNode k k)}
    (h₁ : cs.length ≤ k * k) (h₂ : ∀ b ∈ cs, Valid b) :
    (DepthFirst.frames (cs.map (wire ctx))).length ≤ frameBound k ctx := by
  have hl := frames_length_le (cs.map (wire ctx)) (payloadBound k ctx) (by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    exact wire_length_le ctx b (h₂ b hb).2)
  rw [List.length_map] at hl
  exact hl.trans (Nat.mul_le_mul_right _ h₁)

/- The generator's physical inputs are bounded by twice the parent wire length plus one. -/
theorem generator_size_le {k : ℕ} (ctx : List Bool) (p : Partial k k) (f : ℕ) :
    AssignmentChildren.wireSize (generatorInput ctx p f) ≤
      2 * (wire ctx (f + 1, p)).length + 1 := by
  unfold AssignmentChildren.wireSize generatorInput
  dsimp only
  simp only [wire, context, List.length_append, length_delimit, List.length_replicate,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
  omega

/- Only reachable complete tables are passed to the supplied leaf routine. -/
structure Correct {J A : Type} [DecidableEq J] (P : CompleteLeaf J A) (k : ℕ)
    (ctx : List Bool) (leaf : Partial k k → Bool) (U : ℕ) : Prop where
  /- Domain for any complete length-`k` table, including duplicates to be rejected by the leaf. -/
  domain : ∀ row : List (Fin k), row.length = k → P.domain k ctx (row.map Fin.val)
  /- Semantic agreement with the typed algorithm at complete assignments. -/
  verdict : ∀ p : Partial k k, Valid (0, p) → P.verdict k ctx (packedSlots p) = leaf p
  /- Uniform charged leaf clock for all reachable complete tables. -/
  cost : ∀ row : List (Fin k), row.length = k → P.cost k ctx (row.map Fin.val) ≤ U

/- Polynomial overhead: parsing, rebuilding context, generator, and full exit cleanup. -/
def localBound (k : ℕ) (c : List Bool) (U : ℕ) : ℕ :=
  let B := payloadBound k c
  8 * B + 27 + 270 * (2 * B + 2) ^ 3 + frameBound k c + U

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype J] (P : CompleteLeaf J A)

private theorem parsed_mass_le {k : ℕ} (ctx : List Bool) (p : Partial k k) (f : ℕ) (h : f ≤ k) :
    (parsed k f ctx (packedSlots p)).mass ≤ payloadBound k ctx := by
  have hw := packedSlots_bitLength_le p
  unfold payloadBound slotsBound
  simp [parsed, Data.mass, fieldWords, context, length_delimit]
  omega

private theorem expand_mass_le {k : ℕ} (ctx : List Bool) (p : Partial k k) (f : ℕ)
    (h : f ≤ k) (o : List Bool) :
    ({parsed k f ctx (packedSlots p) with ctx := context k ctx, out := o} : Data).mass ≤
      2 * payloadBound k ctx + o.length := by
  have hp := parsed_mass_le ctx p f h
  have hc : (context k ctx).length ≤ payloadBound k ctx := by unfold payloadBound; omega
  change _ ≤ _
  simp only [Data.mass] at hp ⊢
  simp only [parsed, List.length_nil] at hp ⊢
  omega

/- An in-budget, reachable canonical node has the exact local worklist outcome, with
actual bounded calls to the generator or leaf, and clean return stacks on skip and expansion. -/
theorem local_run {k U : ℕ} (ctx : List Bool) (leaf : Partial k k → Bool)
    (spec : Correct P k ctx leaf U) (a : PatternNode k k) (ha : Valid a) :
    (component P).LocalRun (localBound k ctx U) (wire ctx a)
      (encodeOutcome (wire ctx) (enumClassify leaf a)) := by
  obtain ⟨f, p⟩ := a
  let B := payloadBound k ctx
  let C := frameBound k ctx
  let w := packedSlots p
  have hwire := wire_length_le ctx (f, p) ha.2
  obtain ⟨v, hp⟩ := parse_run P ctx (f, p)
  rw [initial_eq] at hp
  cases f with
  | zero =>
    obtain ⟨row, hl, hrow⟩ := complete_shape p ha
    have hd := spec.domain row hl
    have hcost := spec.cost row hl
    rw [← hrow] at hd hcost
    obtain ⟨v', hr⟩ := leaf_run P k ctx w v hd
    have hv := spec.verdict p ha
    rw [hv] at hr
    have hm := parsed_mass_le ctx p 0 (Nat.zero_le _)
    cases he : leaf p with
    | false =>
      simp only [he, Bool.false_eq_true, ite_false] at hr
      simp only [enumClassify, he, Bool.false_eq_true, ite_false, encodeOutcome,
        DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
      have hc := cleanup P (parsed k 0 ctx w) false v'
      refine ⟨false, fun _ => [], ((hp.trans hr).trans hc).mono ?_, rfl⟩
      change (2 * (wire ctx (0, p)).length + 10) + (1 + P.cost k ctx w) +
        ((parsed k 0 ctx w).mass + 1) ≤ 8 * B + 27 + 270 * (2 * B + 2)^3 + C + U
      dsimp only [w, B, C]
      omega
    | true =>
      simp only [he, ite_true] at hr
      simp only [enumClassify, he, ite_true, encodeOutcome,
        DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
      refine ⟨v', _, (hp.trans hr).mono ?_, trivial⟩
      change (2 * (wire ctx (0, p)).length + 10) + (1 + P.cost k ctx w) ≤
        8 * B + 27 + 270 * (2 * B + 2)^3 + C + U
      dsimp only [w, B, C]
      omega
  | succ f =>
    let cs : List (PatternNode k k) := (enumChoices p).map fun z => (f, update p z.1 (some z.2))
    let out := DepthFirst.frames (cs.map (wire ctx))
    have hc : enumClassify leaf (f + 1, p) = .children cs := rfl
    have ⟨hcnt, hvalid⟩ := children_valid ha hc
    have hl := framed_le ctx hcnt hvalid
    obtain ⟨u, hg⟩ := setup_expand P k f ctx w v
    obtain ⟨u', hh⟩ := generate P ctx p f u
    have hz := cleanup P {parsed k f ctx w with ctx := context k ctx, out := out} true u'
    rw [hc]
    simp only [encodeOutcome, DepthFirst.Component.LocalRun, DepthFirst.Component.exit]
    refine ⟨false, update (fun _ => []) output out,
      (((hp.trans hg).trans hh).trans hz).mono ?_, rfl⟩
    have hm := expand_mass_le ctx p f (Nat.le_of_succ_le ha.2) out
    have hctx : (context k ctx).length ≤ B := by unfold B payloadBound; omega
    let S := AssignmentChildren.wireSize (generatorInput ctx p f)
    have hS : S ≤ 2 * B + 1 := (generator_size_le ctx p f).trans (by omega)
    have hk : k ≤ S := by
      have h₁ := PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode w)
      rw [packedSlots_length p] at h₁
      unfold S AssignmentChildren.wireSize generatorInput
      dsimp only [w] at h₁
      dsimp only
      omega
    have hclock := (AssignmentChildren.clock_le_cubic hk hk).trans
      (Nat.mul_le_mul_left 270 (Nat.pow_le_pow_left (show S + 1 ≤ 2 * B + 2 by omega) 3))
    change (2 * (wire ctx (f + 1, p)).length + 10) + (4 * (context k ctx).length + 14) +
      AssignmentChildren.clock S k k +
      (({parsed k f ctx w with ctx := context k ctx, out := out} : Data).mass + 1) ≤
        8 * B + 27 + 270 * (2 * B + 2)^3 + C + U
    dsimp only [w, B, C, out] at *
    omega

/- A wire visit is a reachable typed node and its exact ordered classification. -/
def WireVisit {k : ℕ} (ctx : List Bool) (leaf : Partial k k → Bool)
    (bits : List Bool) (out : DepthFirst.Outcome) : Prop :=
  ∃ a : PatternNode k k, Valid a ∧ bits = wire ctx a ∧
    out = encodeOutcome (wire ctx) (enumClassify leaf a)

omit [DecidableEq J] [DecidableEq A] [Fintype J] in
/- Preserve the order and count of the checked typed worklist trace after encoding it. -/
theorem wire_visits {k : ℕ} (ctx : List Bool) (leaf : Partial k k → Bool)
    {xs log : List (PatternNode k k)} {answer : Bool}
    (h : DepthFirst.Typed.Visits (enumClassify leaf) xs answer log)
    (hx : ∀ a ∈ xs, Valid a) :
    DepthFirst.Visits (WireVisit ctx leaf) (payloadBound k ctx) (frameBound k ctx)
      (xs.map (wire ctx)) answer log.length := by
  apply DepthFirst.Typed.Visits.to_wire_of_invariant (wire ctx) (good := Valid) _ _ _ _ h hx
  · exact fun a ha => ⟨a, ha, rfl, rfl⟩
  · exact fun a ha => wire_length_le ctx a ha.2
  · intro a cs ha hc
    obtain ⟨hn, hv⟩ := children_valid ha hc
    exact framed_le ctx hn hv
  · exact fun _ _ ha hc => (children_valid ha hc).2

variable [Fintype A]

/- The actual prepared-root program terminates in the stated visit envelope. -/
theorem root_run {k U : ℕ} (ctx : List Bool) (leaf : Partial k k → Bool)
    (spec : Correct P k ctx leaf U) (a : PatternNode k k) (ha : Valid a) :
    let root := DepthFirst.frames [wire ctx a]
    let C := component P
    RunLe C.machine.m
      (C.haltTime root.length (payloadBound k ctx) (frameBound k ctx) (localBound k ctx U)
        ((k * k + 1) ^ a.1))
      (initList C.machine root) (haltList C.machine [enumSearch leaf a.1 a.2]) := by
  obtain ⟨fuel, p⟩ := a
  obtain ⟨log, ht, hlog⟩ := enum_visits leaf p fuel
  have hw := wire_visits ctx leaf ht (fun b hb => by simpa using (List.mem_singleton.mp hb) ▸ ha)
  have hr := (component P).runLe_halt (visit := WireVisit ctx leaf)
    (localTime := localBound k ctx U) (fun h _ _ => by
      obtain ⟨b, hb, rfl, rfl⟩ := h
      exact local_run P ctx leaf spec b hb) hw
  simp only [List.map_cons, List.map_nil] at hr
  apply hr.mono
  unfold DepthFirst.Component.haltTime
  dsimp only
  gcongr

/- A callable DFS host, returning at its single live `none` label. -/
noncomputable abbrev callable := TM2Callable.returnProg (component P).machine.m

/- The prepared root returns its exact Boolean with every other tape now empty. -/
theorem root_return {k U : ℕ} (ctx : List Bool) (leaf : Partial k k → Bool)
    (spec : Correct P k ctx leaf U) (a : PatternNode k k) (ha : Valid a) :
    let root := DepthFirst.frames [wire ctx a]
    let C := component P
    RunLe (callable P)
      (C.haltTime root.length (payloadBound k ctx) (frameBound k ctx) (localBound k ctx U)
        ((k * k + 1) ^ a.1))
      (TM2Callable.returnCfg none (initList C.machine root))
      ⟨some none, false, update (fun _ => []) .output [enumSearch leaf a.1 a.2]⟩ := by
  have hr := TM2Callable.return_runLe (root_run P ctx leaf spec a ha)
  rwa [Host.haltList_eq] at hr

end Cslib.Complexity.ClosestLazyEnum
