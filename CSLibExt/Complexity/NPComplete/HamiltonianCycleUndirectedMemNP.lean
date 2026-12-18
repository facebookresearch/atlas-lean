/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FramePairs
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP

A certificate is a list `c` of vertices: a cyclic order of all of them. The check `check i c`
asks that the instance `(n, E)` is well formed and has `n ≥ 3`, that `c` lists `n` vertices below
`n` with no repetition, and that every two consecutive vertices of `c`, the last and the first
included, are joined by an edge of `E`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with
  `n ≥ 3` whose graph has a Hamiltonian cycle (`SimpleGraph.IsHamiltonian.of_cyclic_list`), and
  such an instance passes the vertex list of a Hamiltonian cycle.
* The certificate is short: a Hamiltonian cycle uses `n` distinct edges, so `n` is at most the
  number of entries of `E` (`card_le_length_of_isHamiltonianCycle`), and the vertex list has at most
  `(|x| + 1)²` bits on an encoding `x` (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the check on every pair of frames
  of `Cslib.Complexity.PolynomialEncoding.FramePairs` (`polyVerify`); `checkRaw_eq` relates it to
  `check`.
* `hamiltonianCycleUndirected_mem_NP`: HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FramePairs
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the vertices in the order of a Hamiltonian cycle. -/
private abbrev Certificate := List ℕ

/-- `(u, v)` or `(v, u)` is an entry of the edge list `E`. -/
private def edgeIn (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

/-- An edge has endpoints below `n`, distinct endpoints, and a reversal that is not in `E`. -/
private def edgeOk (n : ℕ) (E : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !E.any fun f => decide (f.1 = e.2) && decide (f.2 = e.1)

/-- Every vertex is joined by an edge to the next one, and the last one to the first one. -/
private def cycleOk (E : List (ℕ × ℕ)) : Certificate → Bool
  | [] => false
  | a :: t => ((a :: t).zip (t ++ [a])).all fun p => edgeIn E p.1 p.2

/-- The check of a certificate against a decoded instance. -/
private def check (i : HamiltonianCycleUndirectedInstance) (c : Certificate) : Bool :=
  decide (2 < i.1) &&
    pairsB (fun e f => !(decide (e.1 = f.1) && decide (e.2 = f.2))) i.2 &&
    i.2.all (edgeOk i.1 i.2) && decide (c.length = i.1) && c.all (fun v => decide (v < i.1)) &&
    pairsB (fun u v => !decide (u = v)) c && cycleOk i.2 c

private theorem isChain_iff_zip {X : Type} (R : X → X → Prop) :
    ∀ l : List X, l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2
  | [] => by simp
  | [_] => by simp
  | x :: y :: l => by
    rw [List.isChain_cons_cons, isChain_iff_zip R (y :: l)]
    simp

/-- Consecutive entries of `a :: t`, the last and the first included, are the consecutive entries
of `a :: t ++ [a]`. -/
private theorem forall_zip_rotate_iff {X : Type} (R : X → X → Prop) (a : X) (t : List X) :
    (∀ p ∈ (a :: t).zip (t ++ [a]), R p.1 p.2) ↔ ((a :: t) ++ [a]).IsChain R := by
  have hz : (a :: (t ++ [a])).zip (t ++ [a]) = (a :: t).zip (t ++ [a]) := by
    simpa using List.zip_append (l₁ := a :: t) (r₁ := [a]) (l₂ := t ++ [a]) (r₂ := [])
      (by simp)
  rw [isChain_iff_zip, List.cons_append, List.tail_cons, hz]

private theorem pairsB_ne_iff {X : Type} [DecidableEq X] (l : List X) :
    pairsB (fun u v => !decide (u = v)) l = true ↔ l.Nodup := by
  rw [pairsB_eq_true]
  simp [List.Nodup]

private theorem pairsB_pair_ne_iff (l : List (ℕ × ℕ)) :
    pairsB (fun e f => !(decide (e.1 = f.1) && decide (e.2 = f.2))) l = true ↔ l.Nodup := by
  rw [pairsB_eq_true]
  refine List.Pairwise.iff fun e f => ?_
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq,
    Prod.mk.injEq, not_and]
  tauto

private theorem edgeIn_iff (E : List (ℕ × ℕ)) (u v : ℕ) :
    edgeIn E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [edgeIn, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e₁, e₂⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨(u, v), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(v, u), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem graph_adj_iff {i : HamiltonianCycleUndirectedInstance} (a b : Fin i.1) :
    (Graph i).Adj a b ↔ a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ i.2 ∨ ((b : ℕ), (a : ℕ)) ∈ i.2) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- **Soundness.** A passing certificate gives a well-formed instance with at least three vertices
whose graph has a Hamiltonian cycle. -/
private theorem check_sound {i : HamiltonianCycleUndirectedInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hE⟩, hedges⟩, hlen⟩, hlt⟩, hc⟩, hcyc⟩ := h
  rw [pairsB_pair_ne_iff] at hE
  rw [pairsB_ne_iff] at hc
  simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_false, not_and] at hedges
  have hwf : WellFormed (n, E) := by
    refine ⟨by omega, hE, fun e he => ?_⟩
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hedges e he
    exact ⟨h₁, h₂, h₃, fun hr => h₄ _ hr rfl rfl⟩
  refine ⟨hwf, by omega, ?_⟩
  -- The certificate as a list of vertices of the graph.
  let l : List (Fin n) := c.pmap (fun v hv => ⟨v, hv⟩) hlt
  have hl : l.map Fin.val = c := by simp [l, List.map_pmap]
  have hll : l.length = n := by simp [l, hlen]
  have hlnodup : l.Nodup := by
    rw [← List.nodup_map_iff Fin.val_injective, hl]
    exact hc
  obtain ⟨a, t, hat⟩ : ∃ a t, l = a :: t := by
    cases hlc : l with
    | nil => rw [hlc] at hll; simp at hll; omega
    | cons a t => exact ⟨a, t, rfl⟩
  have hmem : ∀ v : Fin n, v ∈ l := by
    have hcard : l.toFinset.card = Fintype.card (Fin n) := by
      rw [List.toFinset_card_of_nodup hlnodup, hll, Fintype.card_fin]
    intro v
    rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]
    exact Finset.mem_univ v
  have hcycle : ∀ p ∈ (a :: t).zip (t ++ [a]), (Graph (n, E)).Adj p.1 p.2 := by
    have hc' : cycleOk E (l.map Fin.val) = true := by rw [hl]; exact hcyc
    rw [hat] at hc'
    simp only [List.map_cons, cycleOk, List.all_eq_true] at hc'
    intro p hp
    have hp' : ((p.1 : ℕ), (p.2 : ℕ)) ∈ ((a :: t).map Fin.val).zip
        ((t ++ [a]).map Fin.val) := by
      rw [List.zip_map]
      exact List.mem_map_of_mem hp
    have he := (edgeIn_iff E _ _).mp (by simpa using hc' _ (by simpa using hp'))
    rw [graph_adj_iff]
    refine ⟨fun heq => ?_, he⟩
    rcases he with he | he
    · exact ((hwf.2.2 _ he).2.2.1) (by simp [heq])
    · exact ((hwf.2.2 _ he).2.2.1) (by simp [heq])
  have hchain := (forall_zip_rotate_iff (Graph (n, E)).Adj a t).mp hcycle
  refine SimpleGraph.IsHamiltonian.of_cyclic_list (Graph (n, E)) ((a :: t) ++ [a])
    (by simp) (by simp) hchain ?_ ?_ ?_
  · have : ((a :: t) ++ [a]).tail = (a :: t).rotate 1 := by simp [List.rotate_cons_succ]
    rw [this, List.nodup_rotate, ← hat]
    exact hlnodup
  · intro v
    have : ((a :: t) ++ [a]).tail = (a :: t).rotate 1 := by simp [List.rotate_cons_succ]
    rw [this, List.mem_rotate, ← hat]
    exact hmem v
  · rw [hat] at hll
    simp only [List.length_append, List.length_cons, List.length_nil] at hll ⊢
    omega

/-- The certificate of a Hamiltonian cycle `p = cons h q`: the vertices of `q`. -/
private def certificateOf {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n} (q : G.Walk b a) :
    Certificate :=
  q.support.map Fin.val

/-- **Completeness.** A well-formed instance with at least three vertices whose graph has a
Hamiltonian cycle passes the vertex list of the cycle. -/
private theorem check_complete {i : HamiltonianCycleUndirectedInstance} (hw : WellFormed i)
    (hn : 3 ≤ i.1) {a b : Fin i.1} (h : (Graph i).Adj a b) (q : (Graph i).Walk b a)
    (hp : (SimpleGraph.Walk.cons h q).IsHamiltonianCycle) :
    check i (certificateOf q) = true := by
  classical
  obtain ⟨n, E⟩ := i
  obtain ⟨-, hE, hedges⟩ := hw
  dsimp only at hn h q hp hE hedges ⊢
  have hsupp : q.support.Nodup := by
    have hh := hp.isHamiltonian_tail.isPath.support_nodup
    rw [SimpleGraph.Walk.support_tail_of_not_nil _ hp.isCycle.not_nil,
      SimpleGraph.Walk.support_cons, List.tail_cons] at hh
    exact hh
  have hlen : q.support.length = n := by
    rw [SimpleGraph.Walk.length_support]
    simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨by omega, (pairsB_pair_ne_iff E).mpr hE⟩, fun e he => ?_⟩, by simpa using hlen⟩,
    fun v hv => ?_⟩, (pairsB_ne_iff _).mpr (hsupp.map Fin.val_injective)⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hedges e he
    simp only [edgeOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.any_eq_false, not_and]
    exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, fun f hf h₅ h₆ => h₄ (by rw [← h₅, ← h₆]; exact hf)⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    exact u.isLt
  · -- Consecutive vertices of the cycle are joined by edges.
    obtain ⟨x, s, hxs⟩ := List.exists_cons_of_ne_nil q.support_ne_nil
    have hx : x = b := by
      have := q.head_support
      simp only [hxs, List.head_cons] at this
      exact this
    have hlast : (x :: s).getLast (by simp) = a := by
      have := q.getLast_support
      simp only [hxs] at this
      exact this
    have hchain : ((x :: s) ++ [x]).IsChain (Graph (n, E)).Adj := by
      rw [List.isChain_append]
      refine ⟨by rw [← hxs]; exact q.isChain_adj_support, List.isChain_singleton x, ?_⟩
      intro u hu v hv
      rw [List.getLast?_eq_some_getLast (by simp), Option.mem_some_iff] at hu
      simp only [List.head?_cons, Option.mem_some_iff] at hv
      rw [← hu, ← hv, hlast, hx]
      exact h
    have hzip := (forall_zip_rotate_iff (Graph (n, E)).Adj x s).mpr hchain
    rw [hxs]
    simp only [List.map_cons, cycleOk, List.all_eq_true]
    intro p hp
    have hp' : p ∈ ((x :: s).zip (s ++ [x])).map (Prod.map Fin.val Fin.val) := by
      rw [← List.zip_map]
      simpa using hp
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨-, he⟩ := (graph_adj_iff (i := (n, E)) u v).mp (hzip _ huv)
    exact (edgeIn_iff E _ _).mpr he

/-! ### The certificate is short -/

/-- A Hamiltonian cycle uses `n` distinct edges of the graph, so a well-formed instance whose
graph has a Hamiltonian cycle has at most as many vertices as listed edges. -/
private theorem card_le_length_of_isHamiltonianCycle {i : HamiltonianCycleUndirectedInstance}
    {a : Fin i.1} {p : (Graph i).Walk a a} (hp : p.IsHamiltonianCycle) : i.1 ≤ i.2.length := by
  classical
  have hlen : p.edges.length = i.1 := by
    rw [SimpleGraph.Walk.length_edges, hp.length_eq, Fintype.card_fin]
  have hnodup : (p.edges.map (Sym2.map Fin.val)).Nodup :=
    hp.isCycle.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  have hsub : p.edges.map (Sym2.map Fin.val) ⊆ i.2.map fun e => s(e.1, e.2) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    induction d using Sym2.ind with
    | _ u v =>
      have hadj := p.edges_subset_edgeSet hd
      rw [SimpleGraph.mem_edgeSet, graph_adj_iff] at hadj
      obtain ⟨-, huv | hvu⟩ := hadj
      · exact List.mem_map.mpr ⟨_, huv, by simp⟩
      · exact List.mem_map.mpr ⟨_, hvu, by simp [Sym2.eq_swap]⟩
  have := (hnodup.subperm hsub).length_le
  simp only [List.length_map] at this
  omega

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem length_encode_list_le (c : List ℕ) (b : ℕ) (h : ∀ v ∈ c, v.size ≤ b) :
    (bitEncode c).length ≤ c.length * (2 * b + 1) := by
  induction c with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons v c ih =>
    have hv := h v (by simp)
    have hc := ih fun u hu => h u (by simp [hu])
    change (delimit (bitEncode v) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    have : (bitEncode v).length = v.size := BinaryNatEncoding.length_encodeNat v
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed instance whose graph has a
Hamiltonian cycle, the vertex list of the cycle has at most `(|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : HamiltonianCycleUndirectedInstance}
    (hx : bitDecode x = some i) {a b : Fin i.1} (h : (Graph i).Adj a b) (q : (Graph i).Walk b a)
    (hp : (SimpleGraph.Walk.cons h q).IsHamiltonianCycle) :
    (bitEncode (certificateOf q)).length ≤ (x.length + 1) ^ 2 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨Np, Ep, rfl, hNp, hEp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  have en : decodeNat Np = n := Option.some.inj hNp
  have hcount : (certificateOf q).length ≤ Ep.length := by
    have hl : (certificateOf q).length = n := by
      simp only [certificateOf, List.length_map, SimpleGraph.Walk.length_support]
      simpa only [SimpleGraph.Walk.length_cons, Fintype.card_fin] using hp.length_eq
    have hE := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
    have := card_le_length_of_isHamiltonianCycle hp
    dsimp only at this
    omega
  have hsize : ∀ v ∈ certificateOf q, v.size ≤ Np.length + 1 := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
    have := size_decodeNat_le Np
    rw [en] at this
    exact (Nat.size_le_size u.isLt.le).trans this
  have hl := length_encode_list_le _ _ hsize
  simp only [List.length_append, length_delimit]
  have h₁ : (certificateOf q).length * (2 * (Np.length + 1) + 1) ≤
      Ep.length * (2 * (Np.length + 1) + 1) := Nat.mul_le_mul_right _ hcount
  nlinarith

/-! ### The check on raw bit strings -/

/-- An edge `f` that is the reversal of the edge `e`, read on `delimit e ++ f`. -/
private def revEqRaw (e f : List Bool) : Bool :=
  decide (decodeNat (firstFrame f) = decodeNat (afterFrame e)) &&
    decide (decodeNat (afterFrame f) = decodeNat (firstFrame e))

/-- An edge `e`, read on `delimit (delimit N ++ E) ++ e`. -/
private def edgeOkRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    !anyF revEqRaw e (afterFrame c)

/-- Two different edges `e` and `f`, read on `delimit c ++ delimit e ++ f`. -/
private def pairNeRaw (_ e f : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame e) = decodeNat (firstFrame f)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame f)))

/-- Two different vertices `u` and `v`, read on `delimit c ++ delimit u ++ v`. -/
private def natNeRaw (_ u v : List Bool) : Bool :=
  !decide (decodeNat u = decodeNat v)

/-- A vertex `v` below `N`, read on `delimit N ++ v`. -/
private def vertexOkRaw (N v : List Bool) : Bool :=
  decide (decodeNat v < decodeNat N)

/-- An edge `e` that joins `u` and `v`, read on `delimit (delimit u ++ v) ++ e`. -/
private def edgeJoinsRaw (uv e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame uv))) ||
  (decide (decodeNat (firstFrame e) = decodeNat (afterFrame uv)) &&
    decide (decodeNat (afterFrame e) = decodeNat (firstFrame uv)))

/-- Vertices `u` and `v` joined by an edge of `E`, read on `delimit E ++ delimit u ++ v`. -/
private def adjRaw (E u v : List Bool) : Bool :=
  anyF edgeJoinsRaw (delimit u ++ v) E

/-- The list of frames `w` with its first frame moved to the end. -/
private def rotRaw (w : List Bool) : List Bool :=
  afterFrame w ++ delimit (firstFrame w)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat [false, true] < decodeNat (firstFrame x)) &&
    pairsF pairNeRaw [] (afterFrame x) &&
    allF edgeOkRaw (delimit (firstFrame x) ++ afterFrame x) (afterFrame x) &&
    frameCountEq (firstFrame x) w && allF vertexOkRaw (firstFrame x) w &&
    pairsF natNeRaw [] w && all2 adjRaw (afterFrame x) w (rotRaw w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := HamiltonianCycleUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem edgeOkRaw_eq (N Ew e : List Bool) {E : List (ℕ × ℕ)} {d : ℕ × ℕ}
    (hE : bitDecode Ew = some E) (he : bitDecode e = some d) :
    edgeOkRaw (delimit N ++ Ew) e = edgeOk (decodeNat N) E d := by
  obtain ⟨d₁, d₂⟩ := d
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [edgeOkRaw, edgeOk, firstFrame_delimit, afterFrame_delimit,
    decodeNat_eq_of_decode he₁, decodeNat_eq_of_decode he₂]
  rw [anyF_decode hE]
  intro f g hf
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [revEqRaw, decodeNat_eq_of_decode hf₁, decodeNat_eq_of_decode hf₂,
    decodeNat_eq_of_decode he₁, decodeNat_eq_of_decode he₂]

private theorem adjRaw_eq (Ew u v : List Bool) {E : List (ℕ × ℕ)} {a b : ℕ}
    (hE : bitDecode Ew = some E) (hu : bitDecode (α := ℕ) u = some a)
    (hv : bitDecode (α := ℕ) v = some b) : adjRaw Ew u v = edgeIn E a b := by
  simp only [adjRaw, edgeIn]
  rw [anyF_decode hE]
  intro f g hf
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨hf₁, hf₂⟩ := decode_pair_fields hf
  simp only [edgeJoinsRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode hf₁,
    decodeNat_eq_of_decode hf₂, decodeNat_eq_of_decode hu, decodeNat_eq_of_decode hv]

/-- The rotation of a decoded list of vertices decodes to the rotated list. -/
private theorem decode_rotRaw {w : List Bool} {a : ℕ} {t : List ℕ}
    (hw : bitDecode (α := List ℕ) w = some (a :: t)) :
    ∃ pa wt, w = delimit pa ++ wt ∧ bitDecode (α := ℕ) pa = some a ∧
      bitDecode (α := List ℕ) wt = some t ∧
      bitDecode (α := List ℕ) (rotRaw w) = some (t ++ [a]) := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some (a :: t) at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases bs with
  | nil => simp at hm
  | cons pa bs =>
    rw [List.mapM_cons] at hm
    obtain ⟨a', ha, hm'⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨t', ht, hat⟩ := Option.bind_eq_some_iff.mp hm'
    simp only [Option.pure_def, Option.some.injEq, List.cons.injEq] at hat
    obtain ⟨rfl, rfl⟩ := hat
    have hwt : bitDecode (α := List ℕ) (bs.map delimit).flatten = some t' := by
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit]
      exact ht
    refine ⟨pa, (bs.map delimit).flatten, by rw [ew]; simp, ha, hwt, ?_⟩
    have hr : rotRaw w = ((bs ++ [pa]).map delimit).flatten := by
      rw [ew]
      simp [rotRaw]
    rw [hr]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    change List.mapM bitDecode (bs ++ [pa]) = some (t' ++ [a'])
    rw [List.mapM_append, ht]
    simp [ha]

private theorem decode_nil_eq {w : List Bool} (hw : bitDecode (α := List ℕ) w = some []) :
    w = [] := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some [] at hw
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hw
  have ew := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  cases bs with
  | nil => simpa using ew
  | cons b bs =>
    rw [List.mapM_cons] at hm
    obtain ⟨a', -, hm'⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨t', -, hat⟩ := Option.bind_eq_some_iff.mp hm'
    simp at hat

private theorem cycleRaw_eq (Ew w : List Bool) {E : List (ℕ × ℕ)} {c : Certificate}
    (hE : bitDecode Ew = some E) (hw : bitDecode w = some c) :
    all2 adjRaw Ew w (rotRaw w) = cycleOk E c := by
  cases c with
  | nil =>
    rw [decode_nil_eq hw]
    simp [all2, rotRaw, cycleOk, undelimitBlocks]
    rfl
  | cons a t =>
    obtain ⟨pa, wt, -, -, -, hr⟩ := decode_rotRaw hw
    rw [all2_decode hw hr fun u v x y hu hv => adjRaw_eq Ew u v hE hu hv]
    simp [cycleOk]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : HamiltonianCycleUndirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have en := decodeNat_eq_of_decode hN
  have h2 : decodeNat [false, true] = 2 := rfl
  simp only [checkRaw, check, h2, en]
  rw [pairsF_decode hE (R := fun e f => !(decide (e.1 = f.1) && decide (e.2 = f.2)))
      (fun y z d d' hy hz => by
        obtain ⟨hy₁, hy₂⟩ := decode_pair_fields hy
        obtain ⟨hz₁, hz₂⟩ := decode_pair_fields hz
        simp only [pairNeRaw, decodeNat_eq_of_decode hy₁, decodeNat_eq_of_decode hy₂,
          decodeNat_eq_of_decode hz₁, decodeNat_eq_of_decode hz₂]),
    allF_decode hE (fun e d he => by rw [edgeOkRaw_eq _ _ e hE he, en]),
    frameCountEq_decode hw, allF_decode hw (Q := fun v => decide (v < n))
      (fun v a hv => by simp only [vertexOkRaw, decodeNat_eq_of_decode hv, en]),
    pairsF_decode hw (R := fun u v => !decide (u = v))
      (fun y z a b hy hz => by
        simp only [natNeRaw, decodeNat_eq_of_decode hy, decodeNat_eq_of_decode hz]),
    cycleRaw_eq _ w hE hw, en]

private theorem verify_of_decode {x w : List Bool} {i : HamiltonianCycleUndirectedInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNat (a b : List Bool → List Bool) (ha : IsPolyTime a) (hb : IsPolyTime b) :=
    polyNatEq ha hb
  have hRev : IsPolyTime fun s => revEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (hNat _ _ (hA.comp hF) (hF.comp hA)) (hNat _ _ (hA.comp hA) (hF.comp hF))
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (hNat _ _ (hA.comp hF) (hA.comp hA))))
      (polyNotB (polyAnyF hRev hA (hF.comp hA)))
  have hPairNe : IsPolyTime fun s => pairNeRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (combine Bool.and (hNat _ _ ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
      (hNat _ _ ((hA.comp hF).comp hA) ((hA.comp hA).comp hA)))
  have hNatNe : IsPolyTime fun s => natNeRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNotB (hNat _ _ (hA.comp hF) (hA.comp hA))
  have hVertex : IsPolyTime fun s => vertexOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt hA hF
  have hJoins : IsPolyTime fun s => edgeJoinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (hNat _ _ (hA.comp hF) (hF.comp hF)) (hNat _ _ (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (hNat _ _ (hA.comp hF) (hF.comp hA)) (hNat _ _ (hA.comp hA) (hF.comp hF)))
  have hAdj : IsPolyTime fun s => adjRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAnyF hJoins (polyPack (hA.comp hF) (hA.comp hA)) hF
  have hN := hX.comp hF
  have hE := hX.comp hA
  have hRot : IsPolyTime fun s => rotRaw (W s) :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hW.comp hA)
      ((hW.comp hF).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
  have hthree := polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
    [false, true]) hN
  have hEPairs := polyPairsF hPairNe
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hE
  have hEdges := polyAllF hEdge (polyPack hN hE) hE
  have hCount := polyFrameCountEq hN hW
  have hVertices := polyAllF hVertex hN hW
  have hWPairs := polyPairsF hNatNe
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW
  have hCycle := polyAll2 hAdj hE hW hRot
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hthree hEPairs) hEdges) hCount) hVertices) hWPairs)
    hCycle

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable HamiltonianCycleUndirectedInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem hamiltonianCycleUndirected_mem_NP :
    hamiltonianCycleUndirectedDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨(Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none =>
    simp [hamiltonianCycleUndirectedDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [hamiltonianCycleUndirectedDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hn, hham⟩
      obtain ⟨a, p, hp⟩ := hham (by rw [Fintype.card_fin]; omega)
      cases p with
      | nil => exact absurd hp.isCycle.not_nil (by simp)
      | cons h q =>
        refine ⟨bitEncode (certificateOf q), ?_, ?_⟩
        · simpa using length_certificateOf_le hx h q hp
        · rw [verify_of_decode hx (bitDecode_bitEncode _)]
          exact check_complete hw hn h q hp
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
