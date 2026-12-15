/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
public import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# INDEPENDENT-SET reduces to the OOS problem on a circular genome

A map `reduceCircOOS` on bit strings sending an INDEPENDENT-SET instance `(k, G)`, with `G` a
graph on `n` vertices given by its pair bits (`Cslib.Complexity.Karp.encodeKG`), to an instance
of the orientation of ordered scaffolds problem on the circular genome on the scaffolds
`0, …, n + 2` (`oosCircularDec`), and the correctness of this map:
`indSetDec x = oosCircularDec (reduceCircOOS x)` for every bit string `x`
(`indSetDec_eq_oosCircularDec_reduceCircOOS`).

On the circular genome every non-conflicting realization comes from strands `σ`, and a point is
consistent exactly when `(σ x, σ y)` or `(!σ x, !σ y)` realizes it, where `x` and `y` are its
scaffolds (`isNonConflictingRealization_circular_iff`, `isConsistent_circular_iff`). The
assembly of a decoded instance has the natural numbers as scaffolds, so these facts are carried
over by the relabeling `Fin.val`, which preserves realizations, conflicts and consistency
(`isNonConflictingRealization_map_iff`, `isConsistent_map_iff`).

The scaffold `0` is a reference and the scaffold `v + 1` stands for the vertex `v`, which is
selected when `σ (v + 1) ≠ σ 0`. The instance has:

* for every vertex `v`, the point `(→0, ←(v + 1))` of weight `2`, consistent exactly when `v` is
  selected;
* for every edge `{i, j}` with `i < j`, the points `(→(i + 1), ←(j + 1))`, `(→0, →(i + 1))` and
  `(→0, →(j + 1))`, each of weight `1`, which together contribute `2` unless both `i` and `j`
  are selected, and `0` if they are;
* the bound `K = 2 k + 2 m`, where `m` is the number of edges.

The objective of strands selecting the set `S` is therefore `2 |S| + 2 m - 2 b`, where `b` is the
number of edges with both vertices in `S`. Deleting one vertex of each such edge leaves an
independent set of at least `|S| - b` vertices, so some strands reach `K` exactly when `G` has an
independent set of exactly `k` vertices.

Undecodable input, and input whose number of pair bits is wrong, goes to the empty string, which
does not decode as an OOS instance.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularReduction

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding Finset

/-! ### Relabeling the scaffolds -/

section Map

variable {S T : Type*} [LinearOrder S] [LinearOrder T] {f : S → T} (hf : StrictMono f)
variable {k : ℕ}

-- The extremity `(f s, h)` of the extremity `(s, h)`.
def mapExt (f : S → T) (e : Extremity S) : Extremity T := (f e.1, e.2)

theorem mapExt_injective (hf : StrictMono f) : Function.Injective (mapExt f) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [mapExt, Prod.mk.injEq] at h
  rw [hf.injective h.1, h.2]

theorem realizations_map (p : AssemblyPoint S) : realizations (p.map f hf) = realizations p :=
  rfl

theorem leftEnd_map (p : AssemblyPoint S) (b : Bool × Bool) :
    leftEnd (p.map f hf) b = mapExt f (leftEnd p b) := rfl

theorem rightEnd_map (p : AssemblyPoint S) (b : Bool × Bool) :
    rightEnd (p.map f hf) b = mapExt f (rightEnd p b) := rfl

theorem orientedConflict_map_iff (p p' : AssemblyPoint S) (b b' : Bool × Bool) :
    OrientedConflict (p.map f hf) b (p'.map f hf) b' ↔ OrientedConflict p b p' b' := by
  simp only [OrientedConflict, leftEnd_map, rightEnd_map, (mapExt_injective hf).eq_iff]

/-- **Relabeling preserves non-conflicting realizations.** For a strictly monotone relabeling `f`
of the scaffolds, `q` is a non-conflicting realization of the relabeled assembly exactly when it
is one of the assembly. -/
theorem isNonConflictingRealization_map_iff (A : Fin k → AssemblyPoint S)
    (q : Fin k → Bool × Bool) :
    IsNonConflictingRealization (fun i => (A i).map f hf) q ↔ IsNonConflictingRealization A q :=
  by simp only [IsNonConflictingRealization, IsRealization, realizations_map,
    orientedConflict_map_iff]

theorem findSome?_map_option {α β γ : Type*} (g : α → Option β) (h : β → γ) :
    ∀ l : List α, l.findSome? (fun a => (g a).map h) = (l.findSome? g).map h
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons, List.findSome?_cons]
    cases hg : g a with
    | none => simp [findSome?_map_option g h l]
    | some b => simp

theorem partner_map (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (e : Extremity S) :
    partner (fun i => (A i).map f hf) q (mapExt f e) = (partner A q e).map (mapExt f) := by
  unfold partner
  rw [← findSome?_map_option]
  congr 1
  funext i
  simp only [leftEnd_map, rightEnd_map, (mapExt_injective hf).eq_iff]
  split_ifs <;> rfl

theorem departure_map (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (x : Extremity S) :
    ∀ t, departure (fun i => (A i).map f hf) q (mapExt f x) t =
      (departure A q x t).map (mapExt f)
  | 0 => rfl
  | t + 1 => by
    simp only [departure, departure_map A q x t]
    cases departure A q x t with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_some, partner_map]
      cases partner A q d <;> rfl

theorem arrival_map (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (x : Extremity S)
    (t : ℕ) : arrival (fun i => (A i).map f hf) q (mapExt f x) t =
      (arrival A q x t).map (mapExt f) := by
  unfold arrival
  rw [departure_map]
  cases departure A q x t with
  | none => rfl
  | some d => simp only [Option.map_some, Option.bind_some, partner_map]

/-- **Relabeling preserves consistency.** For a strictly monotone relabeling `f` of the scaffolds,
the relabeled point `o.map f` has a consistent orientation with `q` on the relabeled assembly
exactly when `o` has one on the assembly. -/
theorem isConsistent_map_iff (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (o : AssemblyPoint S) :
    IsConsistent (fun i => (A i).map f hf) q (o.map f hf) ↔ IsConsistent A q o := by
  unfold IsConsistent IsConsistentOriented
  simp only [realizations_map, leftEnd_map, rightEnd_map, arrival_map]
  refine exists_congr fun b => and_congr Iff.rfl (exists_congr fun t => ?_)
  rw [← Option.map_some (f := mapExt f)]
  exact (Option.map_injective (mapExt_injective hf)).eq_iff

end Map

/-! ### The map -/

/-- **Edges of an encoded graph.** For a number of vertices `n` and pair bits `bits`, the pairs
`(i, j)` with `i < j < n`, in encoding order, whose pair bit is true. -/
def edges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (pairs n).filter fun e => adjBits n bits e.1 e.2

/-- **Codes of the circular genome.** The encoded unoriented points `(i, i + 1)` for
`i < n + 2`, followed by the encoded unoriented point `(0, n + 2)`. -/
def genomeCodes (n : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (n + 2)).map (fun i => (i, i + 1, 0, 0)) ++ [(0, n + 2, 0, 0)]

/-- **Codes of the vertex points.** For every vertex `v < n`, the encoded point `(→0, ←(v + 1))`
with weight `2`. -/
def vertexCodes (n : ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  (List.range n).map fun v => ((0, v + 1, 1, 2), 2)

/-- **Codes of the points of an edge.** For an edge `(i, j)`, the encoded points
`(→(i + 1), ←(j + 1))`, `(→0, →(i + 1))` and `(→0, →(j + 1))`, each with weight `1`. -/
def edgeCodes (e : ℕ × ℕ) : List ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  [((e.1 + 1, e.2 + 1, 1, 2), 1), ((0, e.1 + 1, 1, 1), 1), ((0, e.2 + 1, 1, 1), 1)]

/-- **The OOS instance of an INDEPENDENT-SET instance.** The circular genome on the scaffolds
`0, …, n + 2`, the points of the edges in encoding order followed by the vertex points, and the
bound `2 k + 2 m`, where `m` is the number of edges. -/
def oosOf (k n : ℕ) (bits : List Bool) : OOSInstance :=
  (genomeCodes n, (edges n bits).flatMap edgeCodes ++ vertexCodes n,
    2 * k + 2 * (edges n bits).length)

/-- **The reduction on bit strings.** A bit string `1^k 0 1^n 0 b` whose list `b` has one bit per
pair `i < j < n` goes to the canonical encoding of `oosOf k n b`; every other bit string goes to
the empty string. -/
def reduceCircOOS (x : List Bool) : List Bool :=
  match decodeKG x with
  | some (k, n, bits) =>
    if bits.length = (pairs n).length then bitEncode (oosOf k n bits) else []
  | none => []

/-! ### Decoding the instance -/

-- A code `c` of an orientation admits the strand `b`: it is `0` (unknown), or `1` (original)
-- with `b` true, or `2` (reverse) with `b` false.
def LitOK (c : ℕ) (b : Bool) : Prop := c = 0 ∨ (c = 1 ∧ b = true) ∨ (c = 2 ∧ b = false)

instance (c : ℕ) (b : Bool) : Decidable (LitOK c b) := by
  unfold LitOK
  infer_instance

theorem decodeOrientation_eq_some {c : ℕ} {a : Option Bool} :
    decodeOrientation c = some a ↔
      (c = 0 ∧ a = none) ∨ (c = 1 ∧ a = some true) ∨ (c = 2 ∧ a = some false) := by
  rcases c with _ | _ | _ | c <;> simp [decodeOrientation, eq_comm]

/-- A decoded point has the scaffolds of its code, and its realizations are the pairs of strands
admitted by its two orientation codes. -/
theorem decodePoint_spec {y : ℕ × ℕ × ℕ × ℕ} {p : AssemblyPoint ℕ}
    (h : decodePoint y = some p) (u v : Bool) :
    p.fst = y.1 ∧ p.snd = y.2.1 ∧
      ((u, v) ∈ realizations p ↔ LitOK y.2.2.1 u ∧ LitOK y.2.2.2 v) := by
  unfold decodePoint at h
  by_cases hlt : y.1 < y.2.1
  swap
  · rw [dite_eq_right hlt] at h
    cases h
  rw [dite_eq_left hlt] at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨rfl, rfl, ?_⟩
  rw [decodeOrientation_eq_some] at ha hb
  simp only [realizations, Finset.mem_filter, Finset.mem_univ, true_and, LitOK]
  rcases ha with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases hb with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    cases u <;> cases v <;> simp [h1, h2]

/-- Codes with increasing scaffolds and orientation codes at most `2` decode. -/
theorem decodePoint_isSome {y : ℕ × ℕ × ℕ × ℕ} (h : y.1 < y.2.1) (ha : y.2.2.1 ≤ 2)
    (hb : y.2.2.2 ≤ 2) : (decodePoint y).isSome := by
  obtain ⟨i, j, a, b⟩ := y
  simp only at h ha hb
  unfold decodePoint
  rw [dite_eq_left h]
  interval_cases a <;> interval_cases b <;> simp [decodeOrientation]

theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      filterMap_eq_map_of fun a' ha' => h a' (List.mem_cons_of_mem a ha')]

theorem mapM_eq_some_filterMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (f a).isSome) → l.mapM f = some (l.filterMap f)
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a List.mem_cons_self)
    have ih := mapM_eq_some_filterMap f l fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    simp [List.mapM_cons, hb, ih]

/-- **The circular genome on natural-number scaffolds.** The points of `circularGenome n`,
relabeled by `Fin.val`. -/
def natGenome (n : ℕ) (i : Fin (n + 3)) : AssemblyPoint ℕ :=
  (circularGenome n i).map Fin.val Fin.val_strictMono

theorem assemblyPoint_eq {p p' : AssemblyPoint ℕ} (h1 : p.fst = p'.fst) (h2 : p.snd = p'.snd)
    (h3 : p.fstOrient = p'.fstOrient) (h4 : p.sndOrient = p'.sndOrient) : p = p' := by
  cases p
  cases p'
  simp_all

theorem natGenome_of_lt {n i : ℕ} (hi : i < n + 2) :
    natGenome n ⟨i, by omega⟩ = ⟨i, i + 1, none, none, Nat.lt_succ_self i⟩ := by
  have hne : (⟨i, by omega⟩ : Fin (n + 3)) ≠ Fin.last (n + 2) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  apply assemblyPoint_eq <;>
    simp [natGenome, AssemblyPoint.map, circularGenome, hne, Fin.val_add, Nat.mod_eq_of_lt,
      show i + 1 < n + 3 by omega]

theorem natGenome_top (n : ℕ) (h : n + 2 < n + 3) :
    natGenome n ⟨n + 2, h⟩ = ⟨0, n + 2, none, none, by omega⟩ := by
  change natGenome n (Fin.last (n + 2)) = _
  apply assemblyPoint_eq <;> simp [natGenome, AssemblyPoint.map, circularGenome]

theorem genomeCodes_filterMap_eq (n : ℕ) :
    (genomeCodes n).filterMap decodePoint =
      (List.range (n + 2)).map
          (fun i => (⟨i, i + 1, none, none, Nat.lt_succ_self i⟩ : AssemblyPoint ℕ)) ++
        [⟨0, n + 2, none, none, by omega⟩] := by
  unfold genomeCodes
  rw [List.filterMap_append, List.filterMap_map,
    filterMap_eq_map_of
      (g := fun i => (⟨i, i + 1, none, none, Nat.lt_succ_self i⟩ : AssemblyPoint ℕ))
      (fun i _ => by simp [decodePoint, decodeOrientation])]
  simp [decodePoint, decodeOrientation]

theorem genomeCodes_filterMap (n : ℕ) :
    (genomeCodes n).filterMap decodePoint = List.ofFn (natGenome n) := by
  rw [genomeCodes_filterMap_eq]
  have hlen : ((List.range (n + 2)).map
      (fun i => (⟨i, i + 1, none, none, Nat.lt_succ_self i⟩ : AssemblyPoint ℕ))).length =
      n + 2 := by simp
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    by_cases hi : i < n + 2
    · rw [List.getElem_append_left (by rw [hlen]; exact hi)]
      simp only [List.getElem_map, List.getElem_range]
      exact (natGenome_of_lt hi).symm
    · have hi' : i = n + 2 := by
        simp only [List.length_ofFn] at h2
        omega
      subst hi'
      rw [List.getElem_append_right (by rw [hlen])]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
      rw [natGenome_top]

/-- Every code of the instance has increasing scaffolds at most `n`, orientation codes `1` or
`2`, and a positive weight. -/
theorem mem_osCodes {k n : ℕ} {bits : List Bool} {y : (ℕ × ℕ × ℕ × ℕ) × ℕ}
    (hy : y ∈ (oosOf k n bits).2.1) :
    y.1.1 < y.1.2.1 ∧ y.1.2.1 ≤ n ∧ 1 ≤ y.1.2.2.1 ∧ y.1.2.2.1 ≤ 2 ∧ 1 ≤ y.1.2.2.2 ∧
      y.1.2.2.2 ≤ 2 ∧ 0 < y.2 := by
  simp only [oosOf, List.mem_append, List.mem_flatMap] at hy
  rcases hy with ⟨e, he, hy⟩ | hy
  · simp only [edges, List.mem_filter] at he
    obtain ⟨i, j⟩ := e
    rw [mem_pairs] at he
    simp only [edgeCodes, List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> dsimp only <;> omega
  · simp only [vertexCodes, List.mem_map, List.mem_range] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    dsimp only
    omega

-- The decoded points of the instance, paired with their weights.
def decodeOs (l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)) : List (AssemblyPoint ℕ × ℕ) :=
  l.filterMap fun y => (decodePoint y.1).map fun p => (p, y.2)

theorem decodeInstance_oosOf (k n : ℕ) (bits : List Bool) :
    decodeInstance (oosOf k n bits) =
      some (List.ofFn (natGenome n), decodeOs (oosOf k n bits).2.1, (oosOf k n bits).2.2) := by
  have h1 : (genomeCodes n).mapM decodePoint = some (List.ofFn (natGenome n)) := by
    rw [mapM_eq_some_filterMap, genomeCodes_filterMap]
    intro y hy
    simp only [genomeCodes, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
      at hy
    rcases hy with ⟨i, -, rfl⟩ | rfl
    · exact decodePoint_isSome (Nat.lt_succ_self i) (by simp) (by simp)
    · exact decodePoint_isSome (by simp) (by simp) (by simp)
  have h2 : (oosOf k n bits).2.1.mapM (fun y => (decodePoint y.1).map fun p => (p, y.2)) =
      some (decodeOs (oosOf k n bits).2.1) := by
    rw [mapM_eq_some_filterMap]
    · rfl
    · intro y hy
      obtain ⟨h1, -, -, h2, -, h3, -⟩ := mem_osCodes hy
      simpa using decodePoint_isSome h1 h2 h3
  unfold decodeInstance
  rw [show (oosOf k n bits).1 = genomeCodes n from rfl, h1, h2]
  rfl

/-! ### The objective as a sum over codes -/

-- The value of a code under strands `σ`: the weight of the code when its orientation codes admit
-- the strands of its scaffolds or their reversals, and `0` otherwise.
def codeVal (σ : ℕ → Bool) (y : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  if (LitOK y.1.2.2.1 (σ y.1.1) ∧ LitOK y.1.2.2.2 (σ y.1.2.1)) ∨
      (LitOK y.1.2.2.1 (!σ y.1.1) ∧ LitOK y.1.2.2.2 (!σ y.1.2.1)) then y.2 else 0

/-- For codes with increasing scaffolds and orientation codes at most `2` (the codes that decode)
and strands `σ`, the total weight of the decoded points `o` such that `(σ x, σ y)` or
`(!σ x, !σ y)` realizes `o`, where `x` and `y` are the scaffolds of `o`, is the sum of the code
values `codeVal σ`. -/
theorem sum_decodeOs (σ : ℕ → Bool) {l : List ((ℕ × ℕ × ℕ × ℕ) × ℕ)}
    (hl : ∀ y ∈ l, y.1.1 < y.1.2.1 ∧ y.1.2.2.1 ≤ 2 ∧ y.1.2.2.2 ≤ 2) :
    ((decodeOs l).map fun o =>
        if (σ o.1.fst, σ o.1.snd) ∈ realizations o.1 ∨
          (!σ o.1.fst, !σ o.1.snd) ∈ realizations o.1 then (o.2 : ℝ) else 0).sum =
      ((l.map (codeVal σ)).sum : ℕ) := by
  induction l with
  | nil => simp [decodeOs]
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := hl y List.mem_cons_self
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (decodePoint_isSome h1 h2 h3)
    have ih' := ih fun y' hy' => hl y' (List.mem_cons_of_mem y hy')
    obtain ⟨hf, hs, hr⟩ := decodePoint_spec hp (σ y.1.1) (σ y.1.2.1)
    have hr' := (decodePoint_spec hp (!σ y.1.1) (!σ y.1.2.1)).2.2
    simp only [decodeOs, List.filterMap_cons, hp, Option.map_some, List.map_cons,
      List.sum_cons] at ih' ⊢
    rw [ih', Nat.cast_add, hf, hs]
    congr 1
    unfold codeVal
    by_cases hc : (LitOK y.1.2.2.1 (σ y.1.1) ∧ LitOK y.1.2.2.2 (σ y.1.2.1)) ∨
        (LitOK y.1.2.2.1 (!σ y.1.1) ∧ LitOK y.1.2.2.2 (!σ y.1.2.1))
    · rw [ite_eq_left (hc.imp hr.2 hr'.2), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (h.imp hr.1 hr'.1)), ite_eq_right hc]
      simp

/-- Under strands `σ`, the codes of an edge `(i, j)` have total value `0` when
`σ (i + 1) ≠ σ 0` and `σ (j + 1) ≠ σ 0`, and `2` otherwise. -/
theorem sum_edgeCodes (σ : ℕ → Bool) (e : ℕ × ℕ) :
    ((edgeCodes e).map (codeVal σ)).sum =
      if σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0 then 0 else 2 := by
  cases h0 : σ 0 <;> cases h1 : σ (e.1 + 1) <;> cases h2 : σ (e.2 + 1) <;>
    simp [edgeCodes, codeVal, LitOK, h0, h1, h2]

theorem sum_vertexCodes (σ : ℕ → Bool) (n : ℕ) :
    ((vertexCodes n).map (codeVal σ)).sum =
      2 * (univ.filter fun v : Fin n => σ (v + 1) ≠ σ 0).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  induction n with
  | zero => simp [vertexCodes]
  | succ n ih =>
    simp only [vertexCodes, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    rw [ih, Fin.sum_univ_castSucc]
    congr 1
    cases h0 : σ 0 <;> cases h1 : σ (n + 1) <;> simp [codeVal, LitOK, h0, h1]

theorem sum_flatMap_nat {α β : Type} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_map_const_nat {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = c * l.length := by
  rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- **The objective of strands.** The total value of the codes of the instance under strands `σ`:
`2` for every edge whose two vertices are not both selected, plus `2` for every selected vertex,
a vertex `v` being selected when `σ (v + 1) ≠ σ 0`. -/
theorem sum_osCodes (σ : ℕ → Bool) (k n : ℕ) (bits : List Bool) :
    (((oosOf k n bits).2.1).map (codeVal σ)).sum =
      ((edges n bits).map fun e =>
          if σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0 then 0 else 2).sum +
        2 * (univ.filter fun v : Fin n => σ (v + 1) ≠ σ 0).card := by
  simp only [oosOf, List.map_append, List.sum_append, sum_flatMap_nat, sum_edgeCodes,
    sum_vertexCodes]

/-! ### Edges and the graph -/

theorem mem_edges {n : ℕ} {bits : List Bool} {i j : ℕ} :
    (i, j) ∈ edges n bits ↔ i < j ∧ j < n ∧ adjBits n bits i j = true := by
  simp [edges, mem_pairs, and_assoc]

theorem adj_of_mem_edges {n : ℕ} {bits : List Bool} {i j : ℕ} (h : (i, j) ∈ edges n bits) :
    ∃ (hi : i < n) (hj : j < n), (toGraph n bits).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  obtain ⟨hij, hj, ha⟩ := mem_edges.1 h
  exact ⟨hij.trans hj, hj, fun he => by simp at he; omega, ha⟩

theorem mem_edges_of_adj {n : ℕ} {bits : List Bool} {u v : Fin n}
    (h : (toGraph n bits).Adj u v) (huv : (u : ℕ) < v) : ((u : ℕ), (v : ℕ)) ∈ edges n bits :=
  mem_edges.2 ⟨huv, v.2, h.2⟩

-- Whether both entries of the pair `e` are vertices in `s`.
def InnerEdge {n : ℕ} (s : Finset (Fin n)) (e : ℕ × ℕ) : Bool :=
  decide ((∃ u ∈ s, (u : ℕ) = e.1) ∧ ∃ v ∈ s, (v : ℕ) = e.2)

theorem length_filter_lt {α : Type} {p q : α → Bool} (l : List α)
    (hpq : ∀ a ∈ l, p a = true → q a = true) {a : α} (ha : a ∈ l) (hpa : p a = false)
    (hqa : q a = true) : (l.filter p).length < (l.filter q).length := by
  have hsplit := List.length_eq_length_filter_add (l := l.filter q) p
  rw [List.filter_filter] at hsplit
  have heq : l.filter (fun x => p x && q x) = l.filter p := by
    apply List.filter_congr
    intro x hx
    cases hp : p x
    · rfl
    · simp [hpq x hx hp]
  rw [heq] at hsplit
  have hmem : a ∈ (l.filter q).filter (fun x => !p x) := by
    simp [List.mem_filter, ha, hpa, hqa]
  have := List.length_pos_of_mem hmem
  omega

/-- **Deleting a vertex of every inner edge.** For a set `s` of vertices, some independent subset
`t` of `s` has at least `|s| - b` vertices, where `b` is the number of edges with both vertices in
`s`. -/
theorem exists_indep_subset {n : ℕ} (bits : List Bool) :
    ∀ (b : ℕ) (s : Finset (Fin n)), ((edges n bits).filter (InnerEdge s)).length = b →
      ∃ t ⊆ s, (∀ u ∈ t, ∀ v ∈ t, ¬(toGraph n bits).Adj u v) ∧
        s.card ≤ t.card + ((edges n bits).filter (InnerEdge s)).length := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro s hb
    by_cases hin : ∃ e ∈ edges n bits, InnerEdge s e = true
    · obtain ⟨⟨i, j⟩, he, hie⟩ := hin
      have hie0 := hie
      simp only [InnerEdge, decide_eq_true_eq] at hie
      obtain ⟨⟨u, hu, hui⟩, -⟩ := hie
      set s' := s.erase u with hs'
      have hlt : ((edges n bits).filter (InnerEdge s')).length <
          ((edges n bits).filter (InnerEdge s)).length := by
        refine length_filter_lt _ (fun e _ he' => ?_) he ?_ ?_
        · simp only [InnerEdge, decide_eq_true_eq, hs', Finset.mem_erase] at he' ⊢
          obtain ⟨⟨a, ⟨-, ha⟩, ha'⟩, ⟨c, ⟨-, hc⟩, hc'⟩⟩ := he'
          exact ⟨⟨a, ha, ha'⟩, ⟨c, hc, hc'⟩⟩
        · simp only [InnerEdge, decide_eq_false_iff_not, hs', Finset.mem_erase, not_and]
          rintro ⟨a, ⟨hau, -⟩, ha⟩
          exact absurd (Fin.ext (ha.trans hui.symm)) hau
        · exact hie0
      obtain ⟨t, hts, hind, hcard⟩ := ih _ (hb ▸ hlt) s' rfl
      refine ⟨t, hts.trans (Finset.erase_subset u s), hind, ?_⟩
      have hcs : s'.card + 1 = s.card := Finset.card_erase_add_one hu
      omega
    · have hin' : ∀ e ∈ edges n bits, InnerEdge s e = false := fun e he => by
        cases h : InnerEdge s e
        · rfl
        · exact absurd ⟨e, he, h⟩ hin
      refine ⟨s, subset_rfl, fun u hu v hv hadj => ?_, by omega⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.ne) with hlt | hgt
      · have h := hin' _ (mem_edges_of_adj hadj hlt)
        unfold InnerEdge at h
        rw [decide_eq_false_iff_not] at h
        exact h ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · have h := hin' _ (mem_edges_of_adj hadj.symm hgt)
        unfold InnerEdge at h
        rw [decide_eq_false_iff_not] at h
        exact h ⟨⟨v, hv, rfl⟩, ⟨u, hu, rfl⟩⟩

/-! ### Correctness -/

theorem sum_edges_split {n : ℕ} (σ : ℕ → Bool) (E : List (ℕ × ℕ)) (s : Finset (Fin n))
    (hs : ∀ e ∈ E, InnerEdge s e = true ↔ σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0) :
    (E.map fun e => if σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0 then 0 else 2).sum +
        2 * (E.filter (InnerEdge s)).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    have ih' := ih fun e' he' => hs e' (List.mem_cons_of_mem e he')
    have he := hs e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    by_cases hc : σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0
    · rw [ite_eq_left hc, ite_eq_left (he.2 hc), List.length_cons]
      omega
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (he.1 h))]
      omega

/-- **Reaching the bound means an independent set.** If the codes of the instance have total
value at least `2 k + 2 m` under some strands, where `m` is the number of edges, the graph has an
independent set of exactly `k` vertices. -/
theorem exists_indepSet_of_le {k n : ℕ} {bits : List Bool} (σ : ℕ → Bool)
    (h : 2 * k + 2 * (edges n bits).length ≤
      (((oosOf k n bits).2.1).map (codeVal σ)).sum) :
    ∃ s, (toGraph n bits).IsNIndepSet k s := by
  classical
  rw [sum_osCodes] at h
  set S := univ.filter fun v : Fin n => σ (v + 1) ≠ σ 0 with hS
  have hsel : ∀ e ∈ edges n bits,
      InnerEdge S e = true ↔ σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0 := by
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, -⟩ := adj_of_mem_edges he
    simp only [InnerEdge, decide_eq_true_eq, hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      exact ⟨hu, hv⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨i, hi⟩, h1, rfl⟩, ⟨⟨j, hj⟩, h2, rfl⟩⟩
  have hsplit := sum_edges_split σ (edges n bits) S hsel
  obtain ⟨t, hts, hind, hcard⟩ := exists_indep_subset bits _ S rfl
  have hk : k ≤ t.card := by omega
  obtain ⟨t', ht't, htk⟩ := Finset.exists_subset_card_eq hk
  refine ⟨t', ⟨fun u hu v hv _ hadj => hind u (ht't hu) v (ht't hv) hadj, htk⟩⟩

/-- **An independent set reaches the bound.** If the graph has an independent set of exactly `k`
vertices, the codes of the instance have total value at least `2 k + 2 m` under some strands,
where `m` is the number of edges. -/
theorem le_of_indepSet {k n : ℕ} {bits : List Bool} {s : Finset (Fin n)}
    (hs : (toGraph n bits).IsNIndepSet k s) :
    ∃ σ : ℕ → Bool,
      2 * k + 2 * (edges n bits).length ≤ (((oosOf k n bits).2.1).map (codeVal σ)).sum := by
  classical
  let σ : ℕ → Bool := fun x => decide (∃ v ∈ s, (v : ℕ) + 1 = x)
  have hσv : ∀ v : Fin n, σ (v + 1) ≠ σ 0 ↔ v ∈ s := by
    intro v
    have h0 : σ 0 = false := by simp [σ]
    rw [h0]
    simp only [σ, ne_eq, decide_eq_false_iff_not, not_not]
    constructor
    · rintro ⟨w, hw, he⟩
      rwa [show w = v from Fin.ext (by omega)] at hw
    · intro hv
      exact ⟨v, hv, rfl⟩
  refine ⟨σ, ?_⟩
  rw [sum_osCodes]
  have hE : ((edges n bits).map fun e =>
      if σ (e.1 + 1) ≠ σ 0 ∧ σ (e.2 + 1) ≠ σ 0 then 0 else 2).sum =
        2 * (edges n bits).length := by
    rw [← sum_map_const_nat]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, j⟩ he
    obtain ⟨hi, hj, hadj⟩ := adj_of_mem_edges he
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    have hi' := (hσv ⟨i, hi⟩).1 h1
    have hj' := (hσv ⟨j, hj⟩).1 h2
    exact hs.1 hi' hj' hadj.ne hadj
  have hV : (univ.filter fun v : Fin n => σ (v + 1) ≠ σ 0) = s := by
    ext v
    simp [hσv]
  rw [hE, hV, hs.2]
  omega

/-! ### The decision problems -/

theorem bitDecode_nil : bitDecode (α := OOSInstance) [] = none := rfl

theorem oosCircularDec_nil : oosCircularDec [] = false := by
  simp [oosCircularDec, oosDecWith, bitDecode_nil]

theorem get_ofFn_natGenome (n : ℕ) :
    (List.ofFn (natGenome n)).get = natGenome n ∘ Fin.cast (List.length_ofFn) := by
  funext i
  simp only [Function.comp_apply, List.get_eq_getElem, List.getElem_ofFn]
  rfl

theorem scaffolds_cast {n n' : ℕ} (h : n' = n) (A : Fin n → AssemblyPoint ℕ) :
    scaffolds (A ∘ Fin.cast h) = scaffolds A := by
  subst h
  rfl

theorem exists_value_cast {n n' : ℕ} (h : n' = n) (A : Fin n → AssemblyPoint ℕ) {m : ℕ}
    (O : Fin m → AssemblyPoint ℕ) (w : Fin m → ℝ) (K : ℝ) :
    (∃ q : Fin n' → Bool × Bool, IsNonConflictingRealization (A ∘ Fin.cast h) q ∧
        K ≤ oosValue (A ∘ Fin.cast h) O w q) ↔
      ∃ q, IsNonConflictingRealization A q ∧ K ≤ oosValue A O w q := by
  subst h
  rfl

theorem mem_scaffolds_natGenome {n s : ℕ} (hs : s ≤ n + 2) : s ∈ scaffolds (natGenome n) := by
  simp only [scaffolds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact Or.inl ⟨⟨s, by omega⟩, by rw [natGenome_of_lt hlt]⟩
  · exact Or.inr ⟨⟨n + 1, by omega⟩, by rw [natGenome_of_lt (by omega)]⟩

-- The point on `Fin (n + 3)` that `Fin.val` relabels to `o`, a point on scaffolds at most
-- `n + 2`.
def pull (n : ℕ) (o : AssemblyPoint ℕ) (ho : o.snd ≤ n + 2) : AssemblyPoint (Fin (n + 3)) :=
  ⟨⟨o.fst, by have := o.fst_lt_snd; omega⟩, ⟨o.snd, by omega⟩, o.fstOrient, o.sndOrient,
    Fin.mk_lt_mk.2 o.fst_lt_snd⟩

theorem map_pull (n : ℕ) (o : AssemblyPoint ℕ) (ho : o.snd ≤ n + 2) :
    (pull n o ho).map Fin.val Fin.val_strictMono = o :=
  assemblyPoint_eq rfl rfl rfl rfl

-- Strands on the natural numbers from strands on `Fin (n + 3)`.
def extend (n : ℕ) (σ : Fin (n + 3) → Bool) (x : ℕ) : Bool :=
  if h : x < n + 3 then σ ⟨x, h⟩ else false

/-- **Consistency with the circular genome on natural-number scaffolds.** For strands `σ` and a
point `o` on scaffolds at most `n + 2`, `o` has a consistent orientation with
`circularRealization n σ` on `natGenome n` exactly when `(σ x, σ y)` or `(!σ x, !σ y)` realizes
it, where `x` and `y` are its scaffolds. -/
theorem isConsistent_natGenome_iff (n : ℕ) (σ : Fin (n + 3) → Bool) (o : AssemblyPoint ℕ)
    (ho : o.snd ≤ n + 2) :
    IsConsistent (natGenome n) (circularRealization n σ) o ↔
      (extend n σ o.fst, extend n σ o.snd) ∈ realizations o ∨
        (!extend n σ o.fst, !extend n σ o.snd) ∈ realizations o := by
  have hfst : o.fst < n + 3 := by have := o.fst_lt_snd; omega
  have hsnd : o.snd < n + 3 := by omega
  have h := isConsistent_map_iff Fin.val_strictMono (circularGenome n) (circularRealization n σ)
    (pull n o ho)
  rw [map_pull] at h
  unfold natGenome
  rw [h, isConsistent_circular_iff,
    show extend n σ o.fst = σ (pull n o ho).fst by simp [extend, pull, hfst],
    show extend n σ o.snd = σ (pull n o ho).snd by simp [extend, pull, hsnd]]
  rfl

/-- **The OOS side of the reduction.** The OOS problem on the circular genome accepts the
encoding of `oosOf k n bits` exactly when the graph `toGraph n bits` has an independent set of
exactly `k` vertices. -/
theorem oosCircularDec_bitEncode_oosOf (k n : ℕ) (bits : List Bool) :
    oosCircularDec (bitEncode (oosOf k n bits)) = true ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  classical
  have hcodes := fun y (hy : y ∈ (oosOf k n bits).2.1) => mem_osCodes hy
  simp only [oosCircularDec, oosDecWith, bitDecode_bitEncode, decodeInstance_oosOf,
    decide_eq_true_eq]
  unfold OOSAccepts
  set Os := decodeOs (oosOf k n bits).2.1 with hOs
  have hOsmem : ∀ o ∈ Os, o.1.fst ∈ scaffolds (natGenome n) ∧
      o.1.snd ∈ scaffolds (natGenome n) ∧ 0 < o.2 ∧ o.1.snd ≤ n + 2 := by
    intro o ho
    simp only [hOs, decodeOs, List.mem_filterMap] at ho
    obtain ⟨y, hy, hyo⟩ := ho
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hyo
    obtain ⟨h1, h2, -, -, -, -, h3⟩ := hcodes y hy
    obtain ⟨hf, hs, -⟩ := decodePoint_spec hp true true
    dsimp only
    refine ⟨?_, ?_, h3, by omega⟩
    · rw [hf]; exact mem_scaffolds_natGenome (by omega)
    · rw [hs]; exact mem_scaffolds_natGenome (by omega)
  have hval : ∀ σ : Fin (n + 3) → Bool,
      oosValue (natGenome n) (fun l : Fin Os.length => (Os.get l).1)
        (fun l => ((Os.get l).2 : ℝ)) (circularRealization n σ) =
        ((((oosOf k n bits).2.1).map (codeVal (extend n σ))).sum : ℕ) := by
    intro σ
    unfold oosValue
    rw [← sum_decodeOs (extend n σ) fun y hy => ?_]
    · simp only [List.get_eq_getElem]
      rw [← Fin.sum_univ_fun_getElem Os fun o =>
        if (extend n σ o.1.fst, extend n σ o.1.snd) ∈ realizations o.1 ∨
          (!extend n σ o.1.fst, !extend n σ o.1.snd) ∈ realizations o.1 then (o.2 : ℝ) else 0]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact if_congr (isConsistent_natGenome_iff n σ _ (hOsmem _ (List.getElem_mem _)).2.2.2)
        rfl rfl
    · obtain ⟨h1, -, -, h2, -, h3, -⟩ := hcodes y hy
      exact ⟨h1, h2, h3⟩
  have hncr : ∀ q, IsNonConflictingRealization (natGenome n) q ↔
      ∃ σ, q = circularRealization n σ := by
    intro q
    unfold natGenome
    rw [isNonConflictingRealization_map_iff, isNonConflictingRealization_circular_iff]
  constructor
  · rintro ⟨-, -, -, q, hq, hK⟩
    simp only [get_ofFn_natGenome] at hq hK
    obtain ⟨q', hq', hK'⟩ := (exists_value_cast _ (natGenome n) _ _ _).1 ⟨q, hq, hK⟩
    obtain ⟨σ, rfl⟩ := (hncr q').1 hq'
    rw [hval σ] at hK'
    exact exists_indepSet_of_le (extend n σ) (by exact_mod_cast hK')
  · rintro ⟨s, hs⟩
    obtain ⟨τ, hτ⟩ := le_of_indepSet hs
    have hτ' : extend n (fun x : Fin (n + 3) => τ x) =
        fun x => if x < n + 3 then τ x else false := by
      funext x
      simp only [extend]
      split_ifs <;> rfl
    have hsum : (((oosOf k n bits).2.1).map (codeVal (extend n fun x : Fin (n + 3) => τ x))).sum =
        (((oosOf k n bits).2.1).map (codeVal τ)).sum := by
      congr 1
      apply List.map_congr_left
      intro y hy
      obtain ⟨h1, h2, -⟩ := hcodes y hy
      simp only [codeVal, hτ', show y.1.1 < n + 3 by omega, show y.1.2.1 < n + 3 by omega,
        ↓reduceIte]
    refine ⟨⟨n, rfl⟩, List.nodup_ofFn.2 fun i j h => ?_, fun o ho => ?_, ?_⟩
    · have key : ∀ a : Fin (n + 3),
          (natGenome n a).fst = (if a.val < n + 2 then a.val else 0) ∧
            (natGenome n a).snd = (if a.val < n + 2 then a.val + 1 else n + 2) := by
        rintro ⟨a, ha⟩
        by_cases ha' : a < n + 2
        · rw [natGenome_of_lt ha']
          simp [ha']
        · obtain rfl : a = n + 2 := by omega
          rw [natGenome_top]
          simp
      have h1 := congrArg AssemblyPoint.fst h
      have h2 := congrArg AssemblyPoint.snd h
      rw [(key i).1, (key j).1] at h1
      rw [(key i).2, (key j).2] at h2
      ext
      split_ifs at h1 h2 <;> omega
    · simp only [get_ofFn_natGenome, scaffolds_cast]
      exact ⟨(hOsmem o ho).1, (hOsmem o ho).2.1, (hOsmem o ho).2.2.1⟩
    · simp only [get_ofFn_natGenome]
      refine (exists_value_cast _ (natGenome n) _ _ _).2
        ⟨circularRealization n fun x : Fin (n + 3) => τ x, (hncr _).2 ⟨_, rfl⟩, ?_⟩
      rw [hval, hsum]
      exact_mod_cast hτ

/-- **Correctness of the reduction.** For every bit string `x`, INDEPENDENT-SET accepts `x`
exactly when the OOS problem on a circular genome accepts `reduceCircOOS x`. -/
theorem indSetDec_eq_oosCircularDec_reduceCircOOS (x : List Bool) :
    indSetDec x = oosCircularDec (reduceCircOOS x) := by
  unfold reduceCircOOS
  split
  · next k n bits hx =>
    rw [decodeKG_eq_some_iff] at hx
    subst hx
    split_ifs with hlen
    · apply Bool.eq_iff_iff.2
      rw [indSetDec, kgDec_encodeKG_eq_true, oosCircularDec_bitEncode_oosOf]
      exact ⟨fun h => h.2, fun h => ⟨hlen, h⟩⟩
    · rw [oosCircularDec_nil, Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
      exact fun h => hlen h.1
  · next hx =>
    rw [oosCircularDec_nil]
    exact kgDec_of_decodeKG_eq_none hx

end Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation.CircularReduction
