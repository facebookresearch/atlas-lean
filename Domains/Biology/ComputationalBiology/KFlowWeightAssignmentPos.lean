/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.KFlowWeightAssignmentKit
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-!
# The position phase of the k-Flow Weight Assignment verifier

A component on `Bool` stacks that starts with the canonical encodings of a list `us` (the arc
tails, of which only the number matters) and a list `pos` (the path entries) on the stacks `U` and
`P`. It counts the frames of `U` into a binary counter `CNT` (`Kit.incS`), then compares every entry
of `P` with the counter (`ltRaw`), and halts at `yes` exactly when every entry is below the number
of arcs (`run`).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Pos

/- The stacks: the two columns, the counter and its buffer, a holding stack, a read buffer and two
comparison scratch stacks. -/
inductive K | U | P | CNT | B | H | Q | S1 | S2
  deriving DecidableEq

instance : Fintype K where
  elems := ⟨↑[K.U, .P, .CNT, .B, .H, .Q, .S1, .S2], by decide⟩
  complete k := by cases k <;> decide

/- The labels. -/
inductive Lab | c0 | c1 | c2 | inc (c : Bool) | incB | p0 | p1 | p2 | t (f : Bool)
  | r1 (o : Bool) | r2 (o : Bool) | p4 | yes | no
  deriving DecidableEq

instance : Fintype Lab where
  elems := ⟨↑[Lab.c0, .c1, .c2, .inc false, .inc true, .incB, .p0, .p1, .p2, .t false, .t true,
    .r1 false, .r1 true, .r2 false, .r2 true, .p4, .yes, .no], by decide⟩
  complete l := by cases l <;> (try rename_i b; cases b) <;> decide


open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification
open Cslib.Complexity.Karp.SSVerify Kit

/- The program. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .c0 => peekB .U .c1 .c1 .p0
  | .c1 => readB .U .Q .c1 .c2 .no
  | .c2 => clr .Q .c2 (.inc true)
  | .inc c => incS .CNT .B .inc .incB c
  | .incB => moveAll .B .CNT .incB .c0
  | .p0 => peekB .P .p1 .p1 .yes
  | .p1 => readB .P .Q .p1 .p2 .no
  | .p2 => moveAll .Q .H .p2 (.t false)
  | .t f => ltRaw .H .CNT .S1 .S2 .t .r1 f
  | .r1 o => moveAll .S1 .H (.r1 o) (.r2 o)
  | .r2 o => moveAll .S2 .CNT (.r2 o) (if o then .p4 else .no)
  | .p4 => clr .H .p4 .p0
  | .yes | .no => .halt

/- The stacks with the columns `u`, `p`, the counter `c` and the holding stack `h`, the other
stacks empty. -/
def st (u p c h : List Bool) : Stk K
  | .U => u | .P => p | .CNT => c | .H => h | _ => []

local notation "e" => Computability.encodeNat

theorem length_encodeNat_le (n : ℕ) : (e n).length ≤ n := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le.2 (Nat.lt_two_pow_self)

theorem delimit_ne_nil (q : List Bool) : delimit q ≠ [] := by cases q <;> simp [delimit]

/- One round of counting. -/
theorem count_step (u : ℕ) (rest p : List Bool) (k : ℕ) :
    Rch prog (2 * (e u).length + 2 * (e (k + 1)).length + 7) .c0 (st (delimit (e u) ++ rest) p
      (e k) []) .c0 (st rest p (e (k + 1)) []) := by
  have h₁ : Rch prog 1 .c0 (st (delimit (e u) ++ rest) p (e k) []) .c1
      (st (delimit (e u) ++ rest) p (e k) []) :=
    (peekB_rch (M := prog) (self := .c0) rfl (st (delimit (e u) ++ rest) p (e k) [])).of_eq
      (by simp only [st]; split <;> simp_all [delimit_ne_nil]) rfl
  have h₂ := readB_rch (M := prog) (self := .c1) (good := .c2) (bad := .no) rfl (by decide)
    (S := st (delimit (e u) ++ rest) p (e k) []) rfl
  have h₃ := clr_rch (M := prog) (self := .c2) (next := .inc true) rfl
    (update (update (st (delimit (e u) ++ rest) p (e k) []) .U rest) .Q
      ((e u).reverse ++ st (delimit (e u) ++ rest) p (e k) [] .Q))
  have h₄ := incS_rch (M := prog) (self := .inc) (back := .incB) (fun _ => rfl) (by decide)
    (e k) true (update (update (update (st (delimit (e u) ++ rest) p (e k) []) .U rest) .Q
      ((e u).reverse ++ st (delimit (e u) ++ rest) p (e k) [] .Q)) .Q []) (by simp [st])
  have h₅ := moveAll_rch (M := prog) (self := .incB) (next := .c0) rfl (by decide)
    (update (update (update (update (update (st (delimit (e u) ++ rest) p (e k) []) .U rest) .Q
      ((e u).reverse ++ st (delimit (e u) ++ rest) p (e k) [] .Q)) .Q []) .CNT []) .B
      ((incB true (e k)).reverse ++ (update (update (update (st (delimit (e u) ++ rest) p (e k)
        []) .U rest) .Q ((e u).reverse ++ st (delimit (e u) ++ rest) p (e k) [] .Q)) .Q []) .B))
  refine ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).of_eq rfl ?_ |>.mono ?_
  · funext x
    cases x <;> simp [st, incB_encodeNat]
  · have : k.size ≤ (k + 1).size := Nat.size_le_size (Nat.le_add_right k 1)
    simp [st, incB_encodeNat, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    omega

/- Counting the frames of `U`. -/
theorem count_run (p : List Bool) :
    ∀ (us : List ℕ) (k : ℕ), Rch prog ((bitEncode us).length * (4 * (k + us.length) + 11)) .c0
      (st (bitEncode us) p (e k) []) .c0 (st [] p (e (k + us.length)) [])
  | [], k => (Rch.refl _ _).mono (Nat.zero_le _)
  | u :: us, k => by
      have h₁ := count_step u (bitEncode us) p k
      have h₂ := count_run p us (k + 1)
      have hk := length_encodeNat_le (k + 1)
      have hl : us.length ≤ (bitEncode us).length := by
        change us.length ≤ ((us.map bitEncode).map delimit).flatten.length
        simpa using length_le_length_flatten_delimit (us.map bitEncode)
      change Rch prog _ .c0 (st (delimit (e u) ++ bitEncode us) p (e k) []) .c0 _
      refine (h₁.trans h₂).of_eq rfl (by simp [Nat.add_assoc, Nat.add_comm 1]) |>.mono ?_
      simp only [List.length_cons]
      change _ ≤ (delimit (e u) ++ bitEncode us).length * _
      simp only [List.length_append, length_delimit]
      nlinarith

/- One entry check: on an entry below the counter, return to `p0`; otherwise halt at `no`. -/
theorem check_step (p n : ℕ) (rest : List Bool) :
    ∃ S', Rch prog (3 * (e p).length + 3 * (e p).length + 12) .p0
      (st [] (delimit (e p) ++ rest) (e n) [])
      (if p < n then .p0 else .no) (if p < n then st [] rest (e n) [] else S') := by
  have h₁ : Rch prog 1 .p0 (st [] (delimit (e p) ++ rest) (e n) []) .p1
      (st [] (delimit (e p) ++ rest) (e n) []) :=
    (peekB_rch (M := prog) (self := .p0) rfl (st [] (delimit (e p) ++ rest) (e n) [])).of_eq
      (by simp only [st]; split <;> simp_all [delimit_ne_nil]) rfl
  have h₂ := readB_rch (M := prog) (self := .p1) (good := .p2) (bad := .no) rfl (by decide)
    (S := st [] (delimit (e p) ++ rest) (e n) []) rfl
  have h₃ := moveAll_rch (M := prog) (self := .p2) (next := .t false) rfl (by decide)
    (update (update (st [] (delimit (e p) ++ rest) (e n) []) .P rest) .Q
      ((e p).reverse ++ st [] (delimit (e p) ++ rest) (e n) [] .Q))
  have hS : update (update (update (update (st [] (delimit (e p) ++ rest) (e n) []) .P rest) .Q
      ((e p).reverse ++ st [] (delimit (e p) ++ rest) (e n) [] .Q)) .Q []) .H
      ((update (update (st [] (delimit (e p) ++ rest) (e n) []) .P rest) .Q
        ((e p).reverse ++ st [] (delimit (e p) ++ rest) (e n) [] .Q) .Q).reverse ++
        update (update (st [] (delimit (e p) ++ rest) (e n) []) .P rest) .Q
          ((e p).reverse ++ st [] (delimit (e p) ++ rest) (e n) [] .Q) .H) =
      st [] rest (e n) (e p) := by
    funext x; cases x <;> simp [st]
  rw [hS] at h₃
  have h₄ : Rch prog (3 * (e p).length + 5) (.t false) (st [] rest (e n) (e p))
      (if p < n then .p4 else .no) (st [] rest (e n) (e p)) := by
    intro v
    obtain ⟨v', r⟩ := ltRaw_test (M := prog) (self := Lab.t) (r₁ := Lab.r1) (r₂ := Lab.r2)
      (out := fun o => if o then Lab.p4 else Lab.no) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (S := st [] rest (e n) (e p)) rfl rfl rfl rfl v
    simp only [show st [] rest (e n) (e p) K.H = e p from rfl,
      show st [] rest (e n) (e p) K.CNT = e n from rfl, ltSer_false_encodeNat,
      decide_eq_true_eq] at r
    exact ⟨v', r⟩
  by_cases hpn : p < n
  · have h₅ := clr_rch (M := prog) (self := .p4) (next := .p0) rfl (st [] rest (e n) (e p))
    refine ⟨st [] rest (e n) [], ?_⟩
    simp only [hpn, ite_true] at h₄ ⊢
    refine ((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).of_eq rfl ?_ |>.mono ?_
    · funext x; cases x <;> simp [st]
    · simp [st]; omega
  · refine ⟨st [] rest (e n) (e p), ?_⟩
    simp only [hpn, ite_false] at h₄ ⊢
    exact (((h₁.trans h₂).trans h₃).trans h₄).mono (by simp [st]; omega)

/- Checking every entry of `P` against the counter. -/
theorem check_run (n : ℕ) : ∀ pos : List ℕ, ∃ S',
    Rch prog (((bitEncode pos).length + 1) * (6 * (bitEncode pos).length + 13)) .p0
      (st [] (bitEncode pos) (e n) []) (if pos.all (· < n) then .yes else .no) S'
  | [] => ⟨st [] [] (e n) [], ((peekB_rch (M := prog) (self := .p0) rfl
      (st [] [] (e n) [])).of_eq rfl rfl).mono
        (by simp [show bitEncode ([] : List ℕ) = [] from rfl])⟩
  | p :: pos => by
      obtain ⟨S', h₁⟩ := check_step p n (bitEncode pos)
      have hle : (e p).length ≤ (delimit (e p)).length := by simp [length_delimit]; omega
      change ∃ S', Rch prog _ .p0 (st [] (delimit (e p) ++ bitEncode pos) (e n) []) _ S'
      have hbe : (bitEncode (p :: pos)).length =
          (delimit (e p)).length + (bitEncode pos).length := by
        change (delimit (e p) ++ bitEncode pos).length = _
        simp
      rw [hbe]
      by_cases hpn : p < n
      · obtain ⟨S'', h₂⟩ := check_run n pos
        simp only [hpn, ite_true] at h₁
        refine ⟨S'', (h₁.trans h₂).of_eq (by simp [hpn]) rfl |>.mono ?_⟩
        simp only [length_delimit] at hle ⊢
        nlinarith
      · refine ⟨S', h₁.of_eq (by simp [hpn]) (by simp [hpn]) |>.mono ?_⟩
        simp only [length_delimit] at hle ⊢
        nlinarith

/- The step bound of the position phase. -/
def bound (lu lp : ℕ) : ℕ := lu * (4 * lu + 11) + 1 + (lp + 1) * (6 * lp + 13)

/- **The position phase.** From the canonical encodings of `us` on `U` and `pos` on `P`, the
phase reaches `yes` if every entry of `pos` is below the number of entries of `us`, and `no`
otherwise. -/
theorem run (us pos : List ℕ) : ∃ S', Rch prog (bound (bitEncode us).length (bitEncode pos).length)
    .c0 (st (bitEncode us) (bitEncode pos) [] []) (if pos.all (· < us.length) then .yes else .no)
    S' := by
  have h₁ := count_run (bitEncode pos) us 0
  have hl : us.length ≤ (bitEncode us).length := by
    change us.length ≤ ((us.map bitEncode).map delimit).flatten.length
    simpa using length_le_length_flatten_delimit (us.map bitEncode)
  obtain ⟨S', h₂⟩ := check_run us.length pos
  have h₁' : Rch prog ((bitEncode us).length * (4 * (0 + us.length) + 11)) .c0
      (st (bitEncode us) (bitEncode pos) (e 0) []) .c0 (st [] (bitEncode pos) (e us.length) []) :=
    h₁.of_eq rfl (by rw [Nat.zero_add])
  have h₀ : Rch prog 1 .c0 (st [] (bitEncode pos) (e us.length) []) .p0
      (st [] (bitEncode pos) (e us.length) []) :=
    (peekB_rch (M := prog) (self := .c0) rfl _).of_eq rfl rfl
  refine ⟨S', ((h₁'.trans h₀).trans h₂).mono ?_⟩
  unfold bound
  nlinarith

end Domains.Biology.ComputationalBiology.KFlowWeightAssignment.Pos
