/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentScan
public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentWalk
public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentArcs
public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentFlows

/-!
# The phases of the k-Flow Weight Assignment verifier compute the certificate check

`colsSem` is what the four phases of the verifier machine compute on the decoded columns: the walk
phase, the position check, the arc phase and the flow phase, each on its own columns.
`colsSem_xCols` shows that on the columns of an instance and a certificate it is the certificate
check `ok`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment

open Scan

/- What the phases compute on decoded columns: sixteen instance columns and nine certificate
columns, read by the walk phase, the position check, the arc phase and the flow phase. -/
def colsSem (xs ws : List (List ℕ)) : Bool :=
  xs.length == 16 && ws.length == 9 &&
    Walk.phaseSem (xs.getD 0 []) (xs.getD 1 []) (xs.getD 2 []) (xs.getD 3 []) (ws.getD 0 [])
      (ws.getD 1 []) (ws.getD 2 []) &&
    (xs.getD 5 []).all (· < (xs.getD 4 []).length) &&
    Arcs.phaseSem (xs.getD 6 []) (xs.getD 7 []) (xs.getD 8 []) (xs.getD 9 []) (ws.getD 3 [])
      (ws.getD 4 []) (xs.getD 10 []) (xs.getD 11 []) (ws.getD 5 []) &&
    Flows.phaseSem (xs.getD 12 []) (xs.getD 13 []) (xs.getD 14 []) (xs.getD 15 []) (ws.getD 6 [])
      (ws.getD 7 []) (ws.getD 8 [])

/-! ## The walk phase -/

/- Each entry is marked last exactly when the next entry is marked first or there is none. -/
def lstGood : List (ℕ × Bool × Bool) → Prop
  | [] => True
  | [o] => o.2.2 = true
  | o :: o' :: E => o.2.2 = o'.2.1 ∧ lstGood (o' :: E)

theorem lstGood_marks_append (R : List (ℕ × Bool × Bool)) (hR : lstGood R)
    (hh : ∀ o ∈ R.head?, o.2.1 = true) : ∀ (b : Bool) (l : List ℕ), lstGood (marks b l ++ R)
  | _, [] => hR
  | b, [a] => by
      cases R with
      | nil => simp [marks, lstGood]
      | cons o' R => exact ⟨by simpa [marks] using (hh o' rfl).symm, hR⟩
  | b, a :: a' :: l => by
      have ih := lstGood_marks_append R hR hh false (a' :: l)
      simp only [marks, List.isEmpty_cons, List.cons_append] at ih ⊢
      exact ⟨rfl, ih⟩

theorem head_flat (P : List (List ℕ)) : ∀ o ∈ (flat P).head?, o.2.1 = true := by
  induction P with
  | nil => simp [flat]
  | cons l P ih =>
    cases l with
    | nil => simpa [flat, tag, marks] using ih
    | cons a l => simp [flat, tag, marks]

theorem lstGood_flat : ∀ P : List (List ℕ), lstGood (flat P)
  | [] => trivial
  | l :: P => by
      have h := lstGood_marks_append (flat P) (lstGood_flat P) (head_flat P) true l
      simpa [flat, tag] using h

/- The first-entry mark of an entry as a number. -/
def fN (o : ℕ × Bool × Bool) : ℕ := if o.2.1 then 1 else 0

theorem walkSem_lengths (s t : ℕ) : ∀ (fs ws us vs : List ℕ), Walk.walkSem s t fs ws us vs = true →
    ws.length = fs.length ∧ us.length = fs.length ∧ vs.length = fs.length
  | [], [], [], [], _ => ⟨rfl, rfl, rfl⟩
  | f :: fs, w :: ws, u :: us, v :: vs, h => by
      simp only [Walk.walkSem, Bool.and_eq_true] at h
      have := walkSem_lengths s t fs ws us vs h.2
      simp [this]
  | [], [], [], _ :: _, h | [], [], _ :: _, _, h | [], _ :: _, _, _, h => by
      simp [Walk.walkSem] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by
      simp [Walk.walkSem] at h

theorem walkSem_eq (s t : ℕ) : ∀ (E : List (ℕ × Bool × Bool)) (W U V : List ℕ), lstGood E →
    W.length = E.length → U.length = E.length → V.length = E.length →
    Walk.walkSem s t (E.map fN) W U V = walkOk s t (entRecs E W U V)
  | [], [], [], [], _, _, _, _ => rfl
  | o :: E, w :: W, u :: U, v :: V, hg, hW, hU, hV => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hW hU hV
      have hg' : lstGood E := by
        cases E with
        | nil => trivial
        | cons o' E => exact hg.2
      have ih := walkSem_eq s t E W U V hg' hW hU hV
      simp only [List.map_cons, Walk.walkSem, Walk.bodyOk, entRecs, List.zip_cons_cons,
        List.zipWith_cons_cons, walkOk]
      rw [ih]
      have hf : (fN o == 0) = !o.2.1 := by unfold fN; cases o.2.1 <;> rfl
      rw [hf]
      congr 1
      congr 1
      cases E with
      | nil =>
        have : o.2.2 = true := hg
        simp [Walk.lookOk, this]
      | cons o' E =>
        obtain ⟨hl, -⟩ := hg
        cases W with
        | nil => simp at hW
        | cons w' W =>
        cases U with
        | nil => simp at hU
        | cons u' U =>
        cases V with
        | nil => simp at hV
        | cons v' V =>
        simp only [List.map_cons, Walk.lookOk, hl, fN]
        cases o'.2.1 <;> simp
  | [], _ :: _, _, _, _, hW, _, _ | [], [], _ :: _, _, _, _, hU, _
  | [], [], [], _ :: _, _, _, _, hV => by simp_all
  | _ :: _, [], _, _, _, hW, _, _ | _ :: _, _ :: _, [], _, _, _, hU, _
  | _ :: _, _ :: _, _ :: _, [], _, _, _, hV => by simp_all

/-! ## The arc phase -/

theorem bne_symm (a b : ℕ) : (a != b) = (b != a) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact ⟨Ne.symm, Ne.symm⟩

theorem beq_symm (a b : ℕ) : (a == b) = (b == a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨Eq.symm, Eq.symm⟩

theorem arcInner_eq (u v r rh : ℕ) : ∀ (L : List ARec) (p q : Bool),
    Arcs.innerSem u v r rh (L.map ARec.u) (L.map ARec.v) (L.map ARec.r) p q =
      ((p || L.any (fun b => b.v == u)) && (q || L.any (fun b => b.u == v)) &&
        L.all (fun b => (b.u != u || b.r == r) && (b.u != v || b.r == rh)))
  | [], p, q => by simp [Arcs.innerSem]
  | b :: L, p, q => by
      simp only [List.map_cons, Arcs.innerSem, arcInner_eq u v r rh L, List.any_cons,
        List.all_cons]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true]
      tauto

theorem arcOuter_eq (s t : ℕ) (L : List ARec) : ∀ L' : List ARec,
    Arcs.outerSem s t (L.map ARec.u) (L.map ARec.v) (L.map ARec.r) (L'.map ARec.u)
      (L'.map ARec.v) (L'.map ARec.r) (L'.map ARec.rh) = L'.all (arcOk s t L)
  | [] => rfl
  | a :: L' => by
      simp only [List.map_cons, Arcs.outerSem, arcInner_eq, arcOuter_eq s t L L', List.all_cons,
        arcOk]
      have hp : L.all (fun b => (b.u != a.u || b.r == a.r) && (b.u != a.v || b.r == a.rh)) =
          L.all (pairOk a) := by
        congr 1
        funext b
        simp only [pairOk, bne_symm b.u, beq_symm b.r]
      rw [hp]
      simp only [Bool.and_assoc]

theorem arcOuter_lengths (s t : ℕ) (ius ivs irs : List ℕ) : ∀ (us vs rs rhs : List ℕ),
    Arcs.outerSem s t ius ivs irs us vs rs rhs = true →
      rs.length = us.length ∧ rhs.length = us.length
  | [], [], [], [], _ => ⟨rfl, rfl⟩
  | u :: us, v :: vs, r :: rs, rh :: rhs, h => by
      simp only [Arcs.outerSem, Bool.and_eq_true] at h
      have := arcOuter_lengths s t ius ivs irs us vs rs rhs h.2
      simp [this]
  | [], [], [], _ :: _, h | [], [], _ :: _, _, h | [], _ :: _, _, _, h => by
      simp [Arcs.outerSem] at h
  | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h | _ :: _, _ :: _, _ :: _, [], h => by
      simp [Arcs.outerSem] at h

theorem arcRecs_maps : ∀ (A : List ((ℕ × ℕ) × ℕ)) (ρ ρh : List ℕ), ρ.length = A.length →
    ρh.length = A.length →
    (arcRecs A ρ ρh).map ARec.u = A.map (·.1.1) ∧ (arcRecs A ρ ρh).map ARec.v = A.map (·.1.2) ∧
      (arcRecs A ρ ρh).map ARec.c = A.map (·.2) ∧ (arcRecs A ρ ρh).map ARec.r = ρ ∧
      (arcRecs A ρ ρh).map ARec.rh = ρh
  | [], [], [], _, _ => by simp [arcRecs]
  | a :: A, r :: ρ, rh :: ρh, h₁, h₂ => by
      have := arcRecs_maps A ρ ρh (by simpa using h₁) (by simpa using h₂)
      simp only [arcRecs, List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons] at this ⊢
      exact ⟨by rw [this.1], by rw [this.2.1], by rw [this.2.2.1], by rw [this.2.2.2.1],
        by rw [this.2.2.2.2]⟩
  | [], _ :: _, _, h, _ | [], [], _ :: _, _, h | _ :: _, [], _, h, _
  | _ :: _, _ :: _, [], _, h => by simp at h

/-! ## The flow phase -/

theorem flowInner_eq (cnt u v c : ℕ) : ∀ (E : List ERec) (acc : ℕ),
    Flows.innerSem cnt u v c (E.map ERec.pos) (E.map ERec.w) (E.map ERec.u) (E.map ERec.v) acc =
      (E.all (fun o => o.pos != cnt || (o.u == u && o.v == v)) &&
        (acc + ((E.filter fun o => o.pos == cnt).map ERec.w).sum == c))
  | [], acc => by simp [Flows.innerSem]
  | o :: E, acc => by
      simp only [List.map_cons, Flows.innerSem]
      by_cases h : o.pos = cnt
      · simp only [h, beq_self_eq_true, ite_true, flowInner_eq cnt u v c E (acc + o.w),
          List.all_cons, bne_self_eq_false, Bool.false_or, List.filter_cons, List.map_cons,
          List.sum_cons]
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.add_assoc]
        tauto
      · have h' : (o.pos == cnt) = false := by simpa using h
        have h'' : (o.pos != cnt) = true := by simpa using h
        simp only [h', Bool.false_eq_true, ite_false, flowInner_eq cnt u v c E acc,
          List.all_cons, h'', Bool.true_or, Bool.true_and, List.filter_cons]

theorem flowOuter_eq (E : List ERec) : ∀ (L : List ARec) (cnt : ℕ),
    Flows.outerSem (E.map ERec.pos) (E.map ERec.w) (E.map ERec.u) (E.map ERec.v) cnt
      (L.map ARec.u) (L.map ARec.v) (L.map ARec.c) = flowsOk E cnt L
  | [], cnt => by cases cnt <;> rfl
  | a :: L, cnt => by
      simp only [List.map_cons, Flows.outerSem, flowInner_eq, flowOuter_eq E L (cnt + 1),
        flowsOk, flowAt, Nat.zero_add]

theorem entRecs_maps : ∀ (E : List (ℕ × Bool × Bool)) (W U V : List ℕ), W.length = E.length →
    U.length = E.length → V.length = E.length →
    (entRecs E W U V).map ERec.pos = E.map (·.1) ∧ (entRecs E W U V).map ERec.w = W ∧
      (entRecs E W U V).map ERec.u = U ∧ (entRecs E W U V).map ERec.v = V
  | [], [], [], [], _, _, _ => by simp [entRecs]
  | o :: E, w :: W, u :: U, v :: V, h₁, h₂, h₃ => by
      have := entRecs_maps E W U V (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
      simp only [entRecs, List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons] at this ⊢
      exact ⟨by rw [this.1], by rw [this.2.1], by rw [this.2.2.1], by rw [this.2.2.2]⟩
  | [], _ :: _, _, _, h, _, _ | [], [], _ :: _, _, _, h, _ | [], [], [], _ :: _, _, _, h
  | _ :: _, [], _, _, h, _, _ | _ :: _, _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, _ :: _, [], _, _, h => by simp at h

theorem map_marks (b : Bool) : ∀ l : List ℕ, (marks b l).map (·.1) = l
  | [] => rfl
  | a :: l => by simp [marks, map_marks false l]

theorem flat_map_fst (P : List (List ℕ)) : (flat P).map (·.1) = P.flatten := by
  induction P with
  | nil => rfl
  | cons l P ih => simpa [flat, tag, map_marks] using ih

theorem empList_isEmpty (P : List (List ℕ)) : (empList P).isEmpty = !(P.any List.isEmpty) := by
  induction P with
  | nil => rfl
  | cons l P ih => cases l <;> simp_all [empList]

/-! ## The phases compute the check -/

theorem length_fstList (P : List (List ℕ)) : (fstList P).length = (flat P).length := by
  simp [fstList]

/- **The phases compute the certificate check.** On the columns of an instance `((s, t, A), P)`
and a certificate `c`, `colsSem` is `ok s t A P c`. -/
theorem colsSem_xCols (s t : ℕ) (A : List ((ℕ × ℕ) × ℕ)) (P : List (List ℕ)) (c : Cert) :
    colsSem (xCols s t A P) (wCols c) = ok s t A P c := by
  obtain ⟨ρ, ρh, W, U, V⟩ := c
  have base : colsSem (xCols s t A P) (wCols (ρ, ρh, W, U, V)) =
      ((Walk.walkSem s t (fstList P) W U V && ((empList P).isEmpty || s == t)) &&
        (P.flatten).all (· < (A.map (·.1.1)).length) &&
        Arcs.outerSem s t (A.map (·.1.1)) (A.map (·.1.2)) ρ (A.map (·.1.1)) (A.map (·.1.2)) ρ ρh &&
        Flows.outerSem P.flatten W U V 0 (A.map (·.1.1)) (A.map (·.1.2)) (A.map (·.2))) := by
    simp only [colsSem, xCols, wCols, List.length_cons, List.length_nil, List.getD_cons_succ,
      List.getD_cons_zero, Walk.phaseSem, Arcs.phaseSem, Flows.phaseSem]
    simp
  rw [base]
  by_cases hl : ρ.length = A.length ∧ ρh.length = A.length ∧ W.length = (flat P).length ∧
      U.length = (flat P).length ∧ V.length = (flat P).length
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hl
    obtain ⟨mu, mv, mc, mr, mrh⟩ := arcRecs_maps A ρ ρh h₁ h₂
    obtain ⟨ep, ew, eu, ev⟩ := entRecs_maps (flat P) W U V h₃ h₄ h₅
    set L := arcRecs A ρ ρh
    set E := entRecs (flat P) W U V
    have hW : Walk.walkSem s t (fstList P) W U V = walkOk s t E :=
      walkSem_eq s t (flat P) W U V (lstGood_flat P) h₃ h₄ h₅
    have hA : Arcs.outerSem s t (A.map (·.1.1)) (A.map (·.1.2)) ρ (A.map (·.1.1)) (A.map (·.1.2))
        ρ ρh = L.all (arcOk s t L) := by
      rw [← mu, ← mv, ← mr, ← mrh]; exact arcOuter_eq s t L L
    have hF : Flows.outerSem P.flatten W U V 0 (A.map (·.1.1)) (A.map (·.1.2)) (A.map (·.2)) =
        flowsOk E 0 L := by
      rw [← flat_map_fst, ← ep, ← mu, ← mv, ← mc]
      conv_lhs => rw [← ew, ← eu, ← ev]
      exact flowOuter_eq E L 0
    have hP : (P.flatten).all (· < (A.map (·.1.1)).length) =
        E.all (fun o => decide (o.pos < A.length)) := by
      rw [← flat_map_fst, ← ep, List.all_map]
      simp [Function.comp_def]
    rw [hW, hA, hF, hP, empList_isEmpty]
    simp only [ok, h₁, h₂, h₃, h₄, h₅, beq_self_eq_true, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true]
    tauto
  · have hok : ok s t A P (ρ, ρh, W, U, V) = false := by
      simp only [ok]
      rw [Bool.eq_false_iff]
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hl ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
        h.1.1.1.1.1.2⟩
    rw [hok, Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hw, -⟩, -⟩, ha⟩, -⟩ := h
    obtain ⟨hw₁, hw₂, hw₃⟩ := walkSem_lengths s t _ _ _ _ hw
    obtain ⟨ha₁, ha₂⟩ := arcOuter_lengths s t _ _ _ _ _ _ _ ha
    rw [length_fstList] at hw₁ hw₂ hw₃
    simp only [List.length_map] at ha₁ ha₂
    exact hl ⟨ha₁, ha₂, hw₁, hw₂, hw₃⟩

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment
