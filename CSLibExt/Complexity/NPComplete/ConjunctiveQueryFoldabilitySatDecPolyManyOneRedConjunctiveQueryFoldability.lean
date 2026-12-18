/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConjunctiveQueryFoldabilityDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SAT reduces to conjunctive query foldability

The reduction goes through GRAPH 3-COLORABILITY. A graph becomes an instance with three domain
elements and one binary relation. The query `Q₂` lists the six atoms `R₀(a, b)` with `a ≠ b`
among the domain elements, and `Q₁` lists the same atoms together with one atom
`R₀(y_u, y_v)` per edge `(u, v)`. A substitution folds `Q₁` onto `Q₂` exactly when it sends the
endpoints of each edge to distinct domain elements, that is, when it is a proper three-coloring.

Vertex names have binary encodings consisting of ones, so a finite-state scan translates the
graphs emitted by the SAT reduction into canonical instance encodings. The construction and
its proof are derived here.

Source (credit for the problem and for a transformation from GRAPH 3-COLORABILITY):
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SR30] CONJUNCTIVE QUERY
FOLDABILITY, p. 233 (not read; unverified);
A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
data bases*, Proceedings of the 9th Annual ACM Symposium on Theory of Computing (STOC 1977),
77-90, doi:10.1145/800105.803397 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private def ones : ℕ → PosNum
  | 0 => .one
  | n + 1 => .bit1 (ones n)

/-- The index of the undistinguished variable that stands for vertex `n`: the number whose
binary expansion is `n + 1` ones. -/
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

private theorem vertex_succ (n : ℕ) : vertex (n + 1) = 2 * vertex n + 1 := by
  simp [vertex, ones, PosNum.cast_bit1]
  omega

private theorem vertex_strictMono : StrictMono vertex :=
  strictMono_nat_of_lt_succ fun n => by rw [vertex_succ]; omega

/-- The six atoms `R₀(a, b)` with `a ≠ b` among the domain elements `0`, `1`, `2`. -/
private def palette : List (ℕ × List (ℕ × ℕ)) :=
  [(0, [(0, 0), (0, 1)]), (0, [(0, 0), (0, 2)]), (0, [(0, 1), (0, 0)]),
    (0, [(0, 1), (0, 2)]), (0, [(0, 2), (0, 0)]), (0, [(0, 2), (0, 1)])]

/-- One atom `R₀(y_u, y_v)` per edge `(u, v)`. -/
private def graphBody (es : List (ℕ × ℕ)) : List (ℕ × List (ℕ × ℕ)) :=
  es.map fun e => (0, [(2, vertex e.1), (2, vertex e.2)])

private def relations : List (ℕ × List (List ℕ)) := [(2, [])]

private def graphInstance (n : ℕ) (es : List (ℕ × ℕ)) : ConjunctiveQueryFoldabilityInstance :=
  (3, relations, 0, vertex n, ([], palette ++ graphBody es), ([], palette))

private theorem mem_palette (s t : ℕ × ℕ) :
    (0, [s, t]) ∈ palette ↔ s.1 = 0 ∧ t.1 = 0 ∧ s.2 < 3 ∧ t.2 < 3 ∧ s.2 ≠ t.2 := by
  obtain ⟨s₁, s₂⟩ := s
  obtain ⟨t₁, t₂⟩ := t
  simp only [palette, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.cons.injEq, and_true, true_and]
  omega

private theorem subst_palette (σ : ℕ → ℕ × ℕ) :
    palette.map (fun a => (a.1, a.2.map (subst σ))) = palette := by
  simp [palette, subst]

private theorem graph_wellFormed (n : ℕ) (es : List (ℕ × ℕ))
    (hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (graphInstance n es) := by
  have hp : ∀ a ∈ palette, a.1 < relations.length ∧
      a.2.length = (relations.getD a.1 (0, [])).1 ∧
      ∀ u ∈ a.2, IsTerm 3 0 (vertex n) u ∧ (u.1 = 1 → u.2 ∈ ([] : List ℕ)) := by
    intro a ha
    simp only [palette, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [relations, IsTerm]
  refine ⟨by simp [graphInstance, relations], ⟨by simp [graphInstance], ?_⟩,
    ⟨by simp [graphInstance], hp⟩⟩
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact hp a ha
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    have h1 := vertex_strictMono (hr e he).1
    have h2 := vertex_strictMono (hr e he).2
    simp [graphInstance, relations, IsTerm, h1, h2]

private theorem graph_feasible (n : ℕ) (es : List (ℕ × ℕ)) :
    ConjunctiveQueryFoldabilityFeasible (graphInstance n es) ↔ ∃ c, ColProper c es := by
  classical
  simp only [ConjunctiveQueryFoldabilityFeasible, graphInstance, List.map_append,
    subst_palette, true_and]
  constructor
  · rintro ⟨σ, _, hσ⟩
    let c : ℕ → Fin 3 := fun u =>
      if hu : (σ (vertex u)).2 < 3 then ⟨(σ (vertex u)).2, hu⟩ else 0
    refine ⟨c, ?_⟩
    intro e he
    have hm : (0, [σ (vertex e.1), σ (vertex e.2)]) ∈ palette := by
      have hx : (0, [σ (vertex e.1), σ (vertex e.2)]) ∈
          (palette ++ (graphBody es).map fun a => (a.1, a.2.map (subst σ))).toFinset := by
        simp only [List.mem_toFinset, List.mem_append, List.mem_map]
        exact Or.inr ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, by simp [subst]⟩
      rw [hσ] at hx
      exact List.mem_toFinset.1 hx
    obtain ⟨_, _, hu, hv, hn⟩ := (mem_palette _ _).1 hm
    simp only [c, dite_eq_left hu, dite_eq_left hv]
    exact fun hh => hn (congrArg Fin.val hh)
  · rintro ⟨c, hc⟩
    have hinv (u : ℕ) : Function.invFun vertex (vertex u) = u :=
      Function.leftInverse_invFun vertex_injective u
    refine ⟨fun k => (0, (c (Function.invFun vertex k) : ℕ)), fun k _ => ?_, ?_⟩
    · exact Or.inl ⟨rfl, (c _).isLt⟩
    · ext a
      simp only [List.mem_toFinset, List.mem_append, or_iff_left_iff_imp]
      intro ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
      have hs (k : ℕ) : subst (fun k => (0, (c (Function.invFun vertex k) : ℕ))) (2, k) =
          (0, (c (Function.invFun vertex k) : ℕ)) := rfl
      simp only [List.map_cons, List.map_nil, hs, hinv]
      exact (mem_palette _ _).2
        ⟨rfl, rfl, (c e.1).isLt, (c e.2).isLt, fun hh => hc e he (Fin.ext hh)⟩

/-! ### The streaming translation -/

/-- Each bit preceded by `true`: `delimit` without its final `false`. -/
private def pre (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

private theorem pre_append (l r : List Bool) : pre (l ++ r) = pre l ++ pre r := by
  simp [pre]

private theorem delimit_eq (l : List Bool) : delimit l = pre l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, pre, ih]

private theorem pre_replicate (n : ℕ) :
    pre (List.replicate n true) = List.replicate (2 * n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ,
      List.replicate_succ, ← ih]
    simp [pre]

private theorem bitEncode_list_append {α : Type} [BitstringEncoding α] (l r : List α) :
    bitEncode (l ++ r) = bitEncode l ++ bitEncode r := by
  change (((l ++ r).map bitEncode).map delimit).flatten =
    ((l.map bitEncode).map delimit).flatten ++ ((r.map bitEncode).map delimit).flatten
  simp

/-- The output for a vertex name opening a term block. -/
private def hdr : List Bool := pre (pre (pre (delimit (bitEncode (2 : ℕ)))))

/-- The output for one `1` of a vertex name. -/
private def unit : List Bool := pre (pre (pre [true]))

/-- The output closing a term block. -/
private def fin : List Bool := pre (pre [false])

private def units : ℕ → List Bool
  | 0 => []
  | n + 1 => unit ++ units n

private theorem pre3_replicate (n : ℕ) :
    pre (pre (pre (List.replicate n true))) = units n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, pre_append, pre_append, pre_append, ih]
    rfl

private theorem term_frame (u : ℕ) :
    pre (pre (delimit (bitEncode ((2, vertex u) : ℕ × ℕ)))) = hdr ++ units (u + 1) ++ fin := by
  change pre (pre (delimit (delimit (bitEncode (2 : ℕ)) ++ bitEncode (vertex u)))) = _
  rw [vertex_code, delimit_eq]
  simp only [pre_append, pre3_replicate, hdr, fin, List.append_assoc]

private theorem atom_frame (u v : ℕ) :
    pre (delimit (bitEncode ((0, [(2, vertex u), (2, vertex v)]) : ℕ × List (ℕ × ℕ)))) =
      fin ++ (hdr ++ units (u + 1) ++ fin) ++ (hdr ++ units (v + 1) ++ fin) ++
        pre [false] := by
  have h : bitEncode ((0, [(2, vertex u), (2, vertex v)]) : ℕ × List (ℕ × ℕ)) =
      [false] ++ (delimit (bitEncode ((2, vertex u) : ℕ × ℕ)) ++
        delimit (bitEncode ((2, vertex v) : ℕ × ℕ))) := by
    change [false] ++ (delimit (bitEncode ((2, vertex u) : ℕ × ℕ)) ++
      (delimit (bitEncode ((2, vertex v) : ℕ × ℕ)) ++ [])) = _
    simp
  rw [h, delimit_eq, pre_append, pre_append, pre_append, pre_append, pre_append,
    term_frame, term_frame]
  rfl

private def scanStep : (Bool × Bool) → Bool → (Bool × Bool) × List Bool
  | (false, false), true => ((false, false), [true, true])
  | (false, false), false =>
    ((false, true), [true, true, false] ++ pre ([false] ++ bitEncode palette))
  | (false, true), true => ((true, false), fin ++ hdr ++ unit)
  | (false, true), false => ((true, true), fin ++ hdr ++ unit ++ fin ++ hdr)
  | (true, false), true => ((true, false), unit)
  | (true, false), false => ((true, true), unit ++ fin ++ hdr)
  | (true, true), true => ((true, true), unit)
  | (true, true), false => ((false, true), unit ++ fin ++ pre [false])

private def tail : List Bool := [false] ++ bitEncode (([], palette) : ConjunctiveQuery)

private theorem scan_second (v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => tail) (true, true) (List.replicate v true ++ false :: r) =
      units v ++ unit ++ fin ++ pre [false] ++
        scan scanStep (fun _ => tail) (false, true) r := by
  induction v with
  | zero => simp [scan, scanStep, units, List.append_assoc]
  | succ v ih => simp [List.replicate_succ, scan, scanStep, units, ih, List.append_assoc]

private theorem scan_first (u v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => tail) (true, false)
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      units u ++ unit ++ fin ++ hdr ++ units v ++ unit ++ fin ++ pre [false] ++
        scan scanStep (fun _ => tail) (false, true) r := by
  induction u with
  | zero => simp [scan, scanStep, units, scan_second, List.append_assoc]
  | succ u ih => simp [List.replicate_succ, scan, scanStep, units, ih, List.append_assoc]

private theorem units_succ' (n : ℕ) : units (n + 1) = units n ++ unit := by
  induction n with
  | zero => simp [units]
  | succ n ih =>
    calc units (n + 1 + 1) = unit ++ units (n + 1) := rfl
      _ = unit ++ (units n ++ unit) := by rw [ih]
      _ = units (n + 1) ++ unit := by rw [← List.append_assoc]; rfl

private theorem scan_edge (u v : ℕ) (r : List Bool) :
    scan scanStep (fun _ => tail) (false, true)
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      pre (delimit (bitEncode ((0, [(2, vertex u), (2, vertex v)]) : ℕ × List (ℕ × ℕ)))) ++
        scan scanStep (fun _ => tail) (false, true) r := by
  rw [atom_frame, units_succ', units_succ']
  cases u with
  | zero => simp [scan, scanStep, units, scan_second, List.append_assoc]
  | succ u =>
    simp [List.replicate_succ, scan, scanStep, units, scan_first, List.append_assoc]

private theorem pre_bitEncode_cons (a : ℕ × List (ℕ × ℕ)) (l : List (ℕ × List (ℕ × ℕ))) :
    pre (bitEncode (a :: l)) = pre (delimit (bitEncode a)) ++ pre (bitEncode l) := by
  rw [← pre_append]
  rfl

private theorem scan_edges (es : List (ℕ × ℕ)) :
    scan scanStep (fun _ => tail) (false, true) (edgeBits es) =
      pre (bitEncode (graphBody es)) ++ tail := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have hx : edgeBits ((u, v) :: es) = List.replicate u true ++
        false :: (List.replicate v true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [hx, scan_edge, ih, show graphBody ((u, v) :: es) =
      (0, [(2, vertex u), (2, vertex v)]) :: graphBody es from rfl, pre_bitEncode_cons,
      List.append_assoc]

private theorem scan_count (n : ℕ) (r : List Bool) :
    scan scanStep (fun _ => tail) (false, false) (List.replicate n true ++ false :: r) =
      List.replicate (2 * n) true ++ [true, true, false] ++
        pre ([false] ++ bitEncode palette) ++
        scan scanStep (fun _ => tail) (false, true) r := by
  induction n with
  | zero => simp [scan, scanStep]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan]
    simp only [scanStep]
    rw [ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ,
      List.replicate_succ]
    simp [List.append_assoc]

private def instPrefix : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit (bitEncode relations) ++ delimit (bitEncode (0 : ℕ))

private def streamStep (q : Option (Bool × Bool)) (b : Bool) :
    Option (Bool × Bool) × List Bool :=
  match q with
  | none => (some (scanStep (false, false) b).1, instPrefix ++ (scanStep (false, false) b).2)
  | some p => (some (scanStep p b).1, (scanStep p b).2)

private def streamFinish : Option (Bool × Bool) → List Bool
  | none => instPrefix
  | some _ => tail

private def streamReduce : List Bool → List Bool := scan streamStep streamFinish none

private theorem stream_some (q : Bool × Bool) (x : List Bool) :
    scan streamStep streamFinish (some q) x = scan scanStep (fun _ => tail) q x := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih => simp [scan, streamStep, ih]

private theorem stream_prefix (b : Bool) (x : List Bool) :
    streamReduce (b :: x) = instPrefix ++ scan scanStep (fun _ => tail) (false, false) (b :: x) :=
  by simp [streamReduce, scan, streamStep, stream_some, List.append_assoc]

private theorem stream_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    streamReduce (encodeE n es) = bitEncode (graphInstance n es) := by
  have hY : delimit (bitEncode (vertex n)) =
      List.replicate (2 * n) true ++ [true, true, false] := by
    rw [vertex_code, delimit_eq, pre_replicate,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.replicate_succ', List.replicate_succ']
    simp
  have hQ : delimit (bitEncode (([], palette ++ graphBody es) : ConjunctiveQuery)) =
      pre ([false] ++ bitEncode palette) ++ pre (bitEncode (graphBody es)) ++ [false] := by
    change delimit ([false] ++ bitEncode (palette ++ graphBody es)) = _
    rw [bitEncode_list_append, delimit_eq, ← List.append_assoc, pre_append]
  have hx : encodeE n es = List.replicate n true ++ false :: edgeBits es := encodeE_eq n es
  have hs : streamReduce (encodeE n es) =
      instPrefix ++ scan scanStep (fun _ => tail) (false, false) (encodeE n es) := by
    cases n with
    | zero => exact stream_prefix false _
    | succ n => exact stream_prefix true _
  rw [hs, hx, scan_count, scan_edges]
  change _ = delimit (bitEncode (3 : ℕ)) ++ (delimit (bitEncode relations) ++
    (delimit (bitEncode (0 : ℕ)) ++ (delimit (bitEncode (vertex n)) ++
      (delimit (bitEncode (([], palette ++ graphBody es) : ConjunctiveQuery)) ++
        bitEncode (([], palette) : ConjunctiveQuery)))))
  rw [hY, hQ]
  simp [instPrefix, tail, List.append_assoc]

private theorem stream_poly : Cslib.Complexity.IsPolyTime streamReduce :=
  polyScan streamStep streamFinish none

private theorem stream_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = conjunctiveQueryFoldabilityDec (streamReduce (encodeE n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, stream_encodeE]
  simp only [and_iff_right hr, conjunctiveQueryFoldabilityDec, bitDecode_bitEncode,
    decide_eq_true_eq, graph_wellFormed n es hr, true_and, graph_feasible,
    colorable_iff_exists_colProper hb]

/-- **SAT reduces to CONJUNCTIVE QUERY FOLDABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR30]; Chandra and Merlin
(1977). -/
public theorem satDec_polyManyOneRed_conjunctiveQueryFoldability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec conjunctiveQueryFoldabilityDec := by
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

end MetaMathlibExt.Complexity.NPComplete.ConjunctiveQueryFoldability
