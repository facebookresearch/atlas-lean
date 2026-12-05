/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Databases.ConjunctiveQueries

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to conjunctive query containment

The graph construction translates proper three-coloring into a homomorphism to a fixed
palette query. Vertex names have binary encodings consisting of ones, so a finite-state scan
translates the loopless graphs emitted by the SAT reduction into canonical query encodings.

Source:
A. K. Chandra and P. M. Merlin, "Optimal implementation of conjunctive queries in relational
data bases", Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397;
S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley (1995),
Theorem 6.2.10(a).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment

open Cslib.Databases.ConjunctiveQueries

/-- An instance: the queries `Q₁` and `Q₂`, each as its head tuple and its body atoms
`(relation, argument tuple)`. -/
abbrev ConjunctiveQueryContainmentInstance :=
  (List ℕ × List (ℕ × List ℕ)) × (List ℕ × List (ℕ × List ℕ))

/-- The query `Q₁` of the instance. -/
def query₁ (i : ConjunctiveQueryContainmentInstance) : CQ := ⟨i.1.1, i.1.2⟩

/-- The query `Q₂` of the instance. -/
def query₂ (i : ConjunctiveQueryContainmentInstance) : CQ := ⟨i.2.1, i.2.2⟩

/-- Well-formedness of an instance: the heads have the same arity, every relation name occurs
with one arity in the atoms of both queries, and every head variable of each query occurs in
an atom of that query. -/
def WellFormed (i : ConjunctiveQueryContainmentInstance) : Prop :=
  (query₁ i).head.length = (query₂ i).head.length ∧
    (∀ a ∈ (query₁ i).body ++ (query₂ i).body, ∀ b ∈ (query₁ i).body ++ (query₂ i).body,
      a.1 = b.1 → a.2.length = b.2.length) ∧
    (∀ x ∈ (query₁ i).head, ∃ a ∈ (query₁ i).body, x ∈ a.2) ∧
    ∀ x ∈ (query₂ i).head, ∃ a ∈ (query₂ i).body, x ∈ a.2

/-- `Q₁` is contained in `Q₂`. -/
def ConjunctiveQueryContainmentFeasible (i : ConjunctiveQueryContainmentInstance) : Prop :=
  Contained (query₁ i) (query₂ i)

open Classical in
/-- CONJUNCTIVE QUERY CONTAINMENT as a decision problem over bitstrings. -/
noncomputable def conjunctiveQueryContainmentDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConjunctiveQueryContainmentInstance) x with
  | some i => decide (WellFormed i ∧ ConjunctiveQueryContainmentFeasible i)
  | none => false

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def ones : ℕ → PosNum
  | 0 => .one
  | n + 1 => .bit1 (ones n)

private def vertex (n : ℕ) : ℕ := (ones n : ℕ)

private theorem vertex_code (n : ℕ) :
    bitEncode (vertex n) = List.replicate (n + 1) true := by
  change Computability.encodeNum ((ones n : ℕ) : Num) = _
  rw [PosNum.of_to_nat]
  change Computability.encodePosNum (ones n) = _
  induction n with
  | zero => rfl
  | succ n ih => simp [ones, Computability.encodePosNum, List.replicate_succ, ih]

private theorem vertex_injective : Function.Injective vertex := by
  intro u v h
  have hc := congrArg (fun n => (bitEncode n).length) h
  simp only [vertex_code, List.length_replicate] at hc
  omega

private def palette : List (ℕ × List ℕ) :=
  [(0, [0, 1]), (0, [0, 2]), (0, [1, 0]),
    (0, [1, 2]), (0, [2, 0]), (0, [2, 1])]

private def graphBody (es : List (ℕ × ℕ)) : List (ℕ × List ℕ) :=
  es.map fun e => (0, [vertex e.1, vertex e.2])

private def graphInstance (es : List (ℕ × ℕ)) :
    ConjunctiveQueryContainmentInstance := (([], palette), ([], graphBody es))

private theorem palette_binary (u v : ℕ) :
    (0, [u, v]) ∈ palette ↔ u < 3 ∧ v < 3 ∧ u ≠ v := by
  simp [palette]
  omega

private theorem graph_wellFormed (es : List (ℕ × ℕ)) :
    WellFormed (graphInstance es) := by
  have arity : ∀ a ∈ palette ++ graphBody es, a.2.length = 2 := by
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · simp only [palette, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
      rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a ha b hb _
    exact (arity a ha).trans (arity b hb).symm
  · simp [graphInstance, query₁]
  · simp [graphInstance, query₂]

private theorem graph_feasible (es : List (ℕ × ℕ)) :
    ConjunctiveQueryContainmentFeasible (graphInstance es) ↔ ∃ c, ColProper c es := by
  classical
  rw [ConjunctiveQueryContainmentFeasible, contained_iff_hom]
  constructor
  · rintro ⟨h, _, hb⟩
    let c : ℕ → Fin 3 := fun u =>
      if hu : h (vertex u) < 3 then ⟨h (vertex u), hu⟩ else 0
    refine ⟨c, ?_⟩
    intro e he
    have hp := hb (0, [vertex e.1, vertex e.2]) (List.mem_map.2 ⟨e, he, rfl⟩)
    obtain ⟨hu, hv, hn⟩ := (palette_binary _ _).1 hp
    simp only [c, dite_eq_left hu, dite_eq_left hv]
    exact fun hh => hn (congrArg Fin.val hh)
  · rintro ⟨c, hc⟩
    have hinv (u : ℕ) : Function.invFun vertex (vertex u) = u :=
      Function.leftInverse_invFun vertex_injective u
    refine ⟨fun u => (c (Function.invFun vertex u) : ℕ), rfl, ?_⟩
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    apply (palette_binary _ _).2
    simp only [hinv]
    exact ⟨(c e.1).isLt, (c e.2).isLt, fun hh => hc e he (Fin.ext hh)⟩

private def quad : List Bool := [true, true, true, true]

private def quads : ℕ → List Bool
  | 0 => []
  | n + 1 => quad ++ quads n

private def opening : List Bool := [true, false, true, true, true, true]

private def closing : List Bool := [true, false, false]

private theorem double_frame (n : ℕ) (r : List Bool) :
    delimit (delimit (List.replicate (n + 1) true) ++ r) =
      quad ++ quads n ++ [true, false] ++ delimit r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change quad ++ delimit (delimit (List.replicate (n + 1) true) ++ r) = _
    rw [ih]
    simp [quads, quad, List.append_assoc]

private theorem atom_frame (u v : ℕ) :
    delimit (bitEncode ((0, [vertex u, vertex v]) : ℕ × List ℕ)) =
      opening ++ quads u ++ opening ++ quads v ++ closing := by
  have h : bitEncode ((0, [vertex u, vertex v]) : ℕ × List ℕ) =
      false :: (delimit (bitEncode (vertex u)) ++ delimit (bitEncode (vertex v))) := by
    change [false] ++ (delimit (bitEncode (vertex u)) ++
      (delimit (bitEncode (vertex v)) ++ [])) = _
    simp
  rw [h, vertex_code, vertex_code]
  simp only [delimit, double_frame]
  have ht := double_frame v []
  simp only [List.append_nil] at ht
  rw [ht]
  simp [quad, opening, closing, List.append_assoc, delimit]

private def scanStep : (Bool × Bool) → Bool → (Bool × Bool) × List Bool
  | (false, false), true => ((false, false), [])
  | (false, false), false => ((false, true), [])
  | (false, true), true => ((true, false), opening ++ quad)
  | (false, true), false => ((true, true), opening ++ opening)
  | (true, false), true => ((true, false), quad)
  | (true, false), false => ((true, true), opening)
  | (true, true), true => ((true, true), quad)
  | (true, true), false => ((false, true), closing)

private theorem scan_second (v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => []) (true, true) (List.replicate v true ++ false :: r) =
      quads v ++ closing ++ scan scanStep (fun _ => []) (false, true) r := by
  induction v with
  | zero => rfl
  | succ v ih => simp [List.replicate_succ, scan, scanStep, quads, ih, List.append_assoc]

private theorem scan_rest (u v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => []) (true, false)
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      quads u ++ opening ++ quads v ++ closing ++
        scan scanStep (fun _ => []) (false, true) r := by
  induction u with
  | zero => simp [scan, scanStep, quads, scan_second, List.append_assoc]
  | succ u ih => simp [List.replicate_succ, scan, scanStep, quads, ih, List.append_assoc]

private theorem scan_edge (u v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => []) (false, true)
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (bitEncode ((0, [vertex u, vertex v]) : ℕ × List ℕ)) ++
        scan scanStep (fun _ => []) (false, true) r := by
  rw [atom_frame]
  cases u with
  | zero => simp [scan, scanStep, quads, scan_second, List.append_assoc]
  | succ u => simp [List.replicate_succ, scan, scanStep, quads, scan_rest,
      List.append_assoc]

private theorem scan_edges (es : List (ℕ × ℕ)) :
    scan scanStep (fun _ => []) (false, true) (edgeBits es) = bitEncode (graphBody es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hout : bitEncode (graphBody ((u, v) :: es)) =
        delimit (bitEncode ((0, [vertex u, vertex v]) : ℕ × List ℕ)) ++
          bitEncode (graphBody es) := rfl
    have hx : edgeBits ((u, v) :: es) = List.replicate u true ++
        false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, scan_edge, ih, hout]

private theorem scan_count (n : ℕ) (r : List Bool) :
    scan scanStep (fun _ => []) (false, false) (List.replicate n true ++ false :: r) =
      scan scanStep (fun _ => []) (false, true) r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, scan, scanStep, ih]

private def queryPrefix : List Bool :=
  delimit (bitEncode (([], palette) : List ℕ × List (ℕ × List ℕ))) ++ [false]

private def streamStep (q : Option (Bool × Bool)) (b : Bool) :
    Option (Bool × Bool) × List Bool :=
  match q with
  | none => (some (scanStep (false, false) b).1, queryPrefix ++ (scanStep (false, false) b).2)
  | some p => (some (scanStep p b).1, (scanStep p b).2)

private def streamFinish : Option (Bool × Bool) → List Bool
  | none => queryPrefix
  | some _ => []

private def streamReduce : List Bool → List Bool := scan streamStep streamFinish none

private theorem stream_some (q : Bool × Bool) (x : List Bool) :
    scan streamStep streamFinish (some q) x = scan scanStep (fun _ => []) q x := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [scan, streamStep, ih]

private theorem stream_prefix (x : List Bool) :
    streamReduce x = queryPrefix ++ scan scanStep (fun _ => []) (false, false) x := by
  cases x with
  | nil => rfl
  | cons b x => simp [streamReduce, scan, streamStep, stream_some, List.append_assoc]

private theorem stream_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    streamReduce (encodeE n es) = bitEncode (graphInstance es) := by
  rw [stream_prefix, encodeE_eq, scan_count, scan_edges]
  rfl

private theorem stream_poly : Cslib.Complexity.IsPolyTime streamReduce :=
  polyScan streamStep streamFinish none

private theorem stream_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = conjunctiveQueryContainmentDec (streamReduce (encodeE n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, stream_encodeE]
  simp only [and_iff_right hr, conjunctiveQueryContainmentDec, bitDecode_bitEncode,
    decide_eq_true_eq, graph_wellFormed, true_and, graph_feasible,
    colorable_iff_exists_colProper hb]

/-- **SAT reduces to CONJUNCTIVE QUERY CONTAINMENT.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Chandra and Merlin (1977); Abiteboul, Hull and Vianu
(1995), Theorem 6.2.10(a). -/
public theorem satDec_polyManyOneRed_conjunctiveQueryContainment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec conjunctiveQueryContainmentDec
    := by
  refine ⟨streamReduce ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp stream_poly, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol]
    apply stream_correct
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol]
    apply stream_correct
    decide

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryContainment
