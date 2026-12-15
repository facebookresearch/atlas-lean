/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexPorts
import Mathlib.Data.List.Nodup

/-!
# The connector terminals are distinct

The port numbering preserves each variable and its position. Clause ports have a separate slot
for each occurrence and side, while apex ports are indexed by the complementary slot list.
Consequently a connector can be attached without identifying two different terminal edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- The used-variable enumeration does not repeat variables. -/
theorem usedVariables_nodup : φ.usedVariables.Nodup := by
  unfold usedVariables
  refine List.Nodup.filterMap ?_ (List.nodup_finRange _)
  have hval (a : Fin n) (b : φ.UsedVariable) (hb : b ∈
      (match h : φ.occurrences a with
      | [] => none
      | q :: _ => some (⟨a, ⟨q, by rw [h]; simp⟩⟩ : φ.UsedVariable))) : b.val = a := by
    split at hb
    · exact (Option.not_mem_none _ hb).elim
    · exact (congrArg Subtype.val (Option.mem_some_iff.mp hb)).symm
  intro a b v ha hb
  exact (hval a v ha).symm.trans (hval b v hb)

/-- Every apex port occurs in the global enumeration. -/
theorem mem_apexPorts (p : φ.ApexPort) : p ∈ φ.apexPorts := by
  rcases p with ⟨v, i⟩
  exact List.mem_flatMap.mpr ⟨v, φ.mem_usedVariables v,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

/-- No apex port appears twice in the global enumeration. -/
theorem apexPorts_nodup : φ.apexPorts.Nodup := by
  unfold apexPorts
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro v _
    apply (List.nodup_finRange _).map
    intro i j h
    exact eq_of_heq (Sigma.mk.inj h).2
  apply List.Pairwise.imp _ φ.usedVariables_nodup
  intro v w hvw
  apply List.disjoint_left.mpr
  intro p hp hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, -, he⟩ := List.mem_map.mp hq
  exact hvw (congrArg Sigma.fst he).symm

/-- A terminal slot keeps its variable and its position in the original cyclic order. -/
abbrev TerminalSlot := Σ v : φ.UsedVariable, Fin (4 * φ.occurrenceCount v + 2)

/-- Turn a terminal slot into the corresponding open terminal vertex of its variable ring. -/
def terminalVertex (p : φ.TerminalSlot) : φ.VariableVertex :=
  ⟨p.1, .inr (junctionRingPort (φ.ringSize p.1) (p.2.cast (φ.ringSize_slots_eq p.1)))⟩

/-- The terminal vertex remembers its slot uniquely. -/
theorem terminalVertex_injective : Function.Injective φ.terminalVertex := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  have huv : u = v := congrArg Sigma.fst h
  subst v
  have h₂ := eq_of_heq (Sigma.mk.inj h).2
  have hr := (junctionRingPort_bijective (variableRingHalfDegree_odd (φ.occurrenceCount u))).1
    (Sum.inr.inj h₂)
  have hv := congrArg (fun p : Fin (2 * φ.ringSize u) => p.val) hr
  have hij : i = j := Fin.ext hv
  subst j
  rfl

/-- A clause terminal identified in the common slot numbering. -/
def cornerSlot (q : φ.Corner) (side : Fin 2) : φ.TerminalSlot :=
  ⟨φ.variableOf q, occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 side⟩

/-- An apex terminal identified in the same slot numbering. -/
def apexSlot (p : φ.ApexPort) : φ.TerminalSlot := ⟨p.1, (φ.apexSlots p.1).get p.2⟩

/-- Different apex ports have different terminal vertices. -/
theorem apexTerminal_injective : Function.Injective φ.apexTerminal := by
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  have hs : φ.apexSlot ⟨u, i⟩ = φ.apexSlot ⟨v, j⟩ := φ.terminalVertex_injective h
  have huv : u = v := congrArg Sigma.fst hs
  subst v
  have hget : (φ.apexSlots u).get i = (φ.apexSlots u).get j := eq_of_heq (Sigma.mk.inj hs).2
  have hnd : (φ.apexSlots u).Nodup := (List.nodup_finRange _).filter _
  have hij := hnd.injective_get hget
  subst j
  rfl

/-- The corner-slot map distinguishes every pair of a clause corner and side. -/
theorem cornerSlot_injective :
    Function.Injective (fun p : φ.Corner × Fin 2 => φ.cornerSlot p.1 p.2) := by
  rintro ⟨q, i⟩ ⟨s, j⟩ hs
  have hvars : φ.variableOf q = φ.variableOf s := congrArg Sigma.fst hs
  have hv := congrArg (fun p : φ.TerminalSlot => p.2.val) hs
  change (occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 i).val =
    (occurrencePort (φ.occurrenceIndex s) (φ.literalAt s).2 j).val at hv
  have hq := occurrencePort_bounds (φ.occurrenceIndex q) (φ.literalAt q).2 i
  have ht := occurrencePort_bounds (φ.occurrenceIndex s) (φ.literalAt s).2 j
  have hi : (φ.occurrenceIndex q).val = (φ.occurrenceIndex s).val := by omega
  have hl := congrArg (fun v : φ.UsedVariable => φ.occurrences v.val) hvars
  have hqa := List.getElem?_idxOf ((φ.mem_occurrences (φ.variableOf q).val q).mpr rfl)
  have hsa := List.getElem?_idxOf ((φ.mem_occurrences (φ.variableOf s).val s).mpr rfl)
  have he := congrArg₂ (fun (l : List φ.Corner) (k : ℕ) => l[k]?) hl hi
  have hqs : q = s := Option.some.inj (hqa.symm.trans (he.trans hsa))
  subst s
  have hport : occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 i =
      occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 j :=
    eq_of_heq (Sigma.mk.inj hs).2
  have hp : (φ.occurrenceIndex q, i) = (φ.occurrenceIndex q, j) :=
    occurrencePort_injective (fun _ => (φ.literalAt q).2) hport
  have hside := congrArg (fun p : Fin (φ.occurrenceCount (φ.variableOf q)) × Fin 2 => p.2) hp
  exact Prod.ext rfl hside

/-- Different clause half-edges have different terminal vertices. -/
theorem cornerPort_injective :
    Function.Injective (fun p : φ.Corner × Fin 2 => φ.cornerPort p.1 p.2) :=
  fun _ _ h => φ.cornerSlot_injective (φ.terminalVertex_injective h)

/-- A clause slot is listed as occupied at the corresponding variable. -/
theorem cornerSlot_mem_clauseSlots (q : φ.Corner) (side : Fin 2) :
    (φ.cornerSlot q side).2 ∈ φ.clauseSlots (φ.variableOf q) := by
  unfold clauseSlots
  refine List.mem_map.mpr ⟨(φ.occurrenceIndex q, side), ?_, ?_⟩
  · apply List.mem_product.mpr
    exact ⟨List.mem_finRange _, List.mem_finRange _⟩
  · simp [cornerSlot, occurrenceSign, φ.get_occurrenceIndex q]

/-- An apex terminal and a clause terminal are never the same vertex. -/
theorem apexTerminal_ne_cornerPort (p : φ.ApexPort) (q : φ.Corner) (side : Fin 2) :
    φ.apexTerminal p ≠ φ.cornerPort q side := by
  intro h
  have hs : φ.apexSlot p = φ.cornerSlot q side := φ.terminalVertex_injective h
  have h₁ := φ.cornerSlot_mem_clauseSlots q side
  have h₂ : (φ.apexSlot p).2 ∈ φ.apexSlots p.1 := List.get_mem _ _
  have hnot := (φ.mem_apexSlots _ _).mp h₂
  have hm : (φ.apexSlot p).2 ∈ φ.clauseSlots (φ.apexSlot p).1 := by
    rw [hs]
    exact h₁
  exact hnot hm

/-- Equality of terminal slots is equality of the variable and of the slot's numeric position. -/
theorem terminalSlot_eq_of_values {p q : φ.TerminalSlot}
    (hv : p.1 = q.1) (hi : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩
  change v = w at hv
  subst w
  have h : i = j := Fin.ext hi
  subst j
  rfl

/-- Every open terminal of a variable ring is represented in the original slot numbering. -/
theorem exists_terminalSlot (v : φ.UsedVariable) (endpt : Fin (φ.ringSize v) × Bool) :
    ∃ p : φ.TerminalSlot, φ.terminalVertex p = ⟨v, .inr endpt⟩ := by
  obtain ⟨i, hi⟩ := (junctionRingPort_bijective
    (variableRingHalfDegree_odd (φ.occurrenceCount v))).2 endpt
  let j := i.cast (φ.ringSize_slots_eq v).symm
  have hc : j.cast (φ.ringSize_slots_eq v) = i := Fin.ext rfl
  refine ⟨⟨v, j⟩, ?_⟩
  change (Sigma.mk v (Sum.inr (junctionRingPort (φ.ringSize v)
    (j.cast (φ.ringSize_slots_eq v)))) : φ.VariableVertex) = Sigma.mk v (Sum.inr endpt)
  rw [hc]
  exact congrArg (fun x : Fin (φ.ringSize v) × Bool =>
    (⟨v, Sum.inr x⟩ : φ.VariableVertex)) hi

/-- Every open variable terminal is used either by a clause edge or by an apex spoke. -/
theorem terminalVertex_clause_or_apex (p : φ.TerminalSlot) :
    (∃ q side, φ.cornerPort q side = φ.terminalVertex p) ∨
      (∃ a, φ.apexTerminal a = φ.terminalVertex p) := by
  rcases p with ⟨v, slot⟩
  by_cases hs : slot ∈ φ.clauseSlots v
  · left
    unfold clauseSlots at hs
    obtain ⟨⟨i, side⟩, -, hpos⟩ := List.mem_map.mp hs
    let q := (φ.occurrences v.val).get i
    have hq : q ∈ φ.occurrences v.val := List.get_mem _ _
    have hv : (φ.variableOf q).val = v.val := (φ.mem_occurrences v.val q).mp hq
    have hvar : φ.variableOf q = v := Subtype.ext hv
    have hidx : (φ.occurrenceIndex q).val = i.val := by
      change (φ.occurrences (φ.variableOf q).val).idxOf q = i.val
      rw [hv]
      have hr := List.idxOf_lt_length_of_mem hq
      have hg : (φ.occurrences v.val).get ⟨_, hr⟩ = q := List.getElem_idxOf hr
      have hi : (⟨(φ.occurrences v.val).idxOf q, hr⟩ : Fin (φ.occurrenceCount v)) = i :=
        (φ.occurrences_nodup v.val).injective_get hg
      exact congrArg Fin.val hi
    have htag : φ.cornerSlot q side = ⟨v, slot⟩ := by
      apply φ.terminalSlot_eq_of_values hvar
      have he := congrArg (fun i : Fin (4 * φ.occurrenceCount v + 2) => i.val) hpos
      change (occurrencePort (φ.occurrenceIndex q) (φ.literalAt q).2 side).val = slot.val
      change (occurrencePort i (φ.occurrenceSign v i) side).val = slot.val at he
      have hsign : φ.occurrenceSign v i = (φ.literalAt q).2 := rfl
      simp only [occurrencePort] at he ⊢
      rw [hsign] at he
      rwa [hidx]
    exact ⟨q, side, congrArg φ.terminalVertex htag⟩
  · right
    have hm := (φ.mem_apexSlots v slot).mpr hs
    let i : Fin (φ.apexSlots v).length := ⟨_, List.idxOf_lt_length_of_mem hm⟩
    have hi : (φ.apexSlots v).get i = slot := List.getElem_idxOf i.isLt
    exact ⟨⟨v, i⟩, congrArg (fun r => φ.terminalVertex ⟨v, r⟩) hi⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
