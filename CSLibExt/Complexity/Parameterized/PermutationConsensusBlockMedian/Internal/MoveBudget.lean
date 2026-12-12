/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.BinaryOrder
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Compare the move count with the budget

Convert the accumulated tokens to a binary integer and compare with the binary budget without
iterating to the value of that budget.
-/

@[expose] public section

section

/- Compare a physical unary move count with a canonical binary threshold. -/
namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MoveBudget

open Turing Computability Function MetaMathlibExt
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal

inductive K | count | threshold | emit (k : EmitSS.K)
  deriving DecidableEq

inductive Lab | tally | unary (l : UnaryNat.Lab) | order (l : BinaryOrder.Lab) | yes | no
  deriving DecidableEq

instance : Fintype K where
  elems := {K.count, .threshold} ∪ Finset.univ.image K.emit
  complete k := by cases k <;> simp

instance : Fintype Lab where
  elems := {Lab.tally, .yes, .no} ∪ Finset.univ.image Lab.unary ∪ Finset.univ.image Lab.order
  complete l := by cases l <;> simp

@[reducible] def Γ : K → Type
  | .count | .threshold => Bool
  | .emit j => EmitSS.Γ j

def unaryEmb : SEmb EmitSS.Γ Γ :=
  ⟨K.emit, fun _ _ h => K.emit.inj h, fun _ => Equiv.refl _⟩

def orderEmb : SEmb (fun _ : BinaryOrder.K => Bool) Γ where
  e := fun | .a => .emit .O | .b => .threshold
  inj lhs rhs h := by cases lhs <;> cases rhs <;> cases h <;> rfl
  ι j := by cases j <;> exact Equiv.refl _

def unaryLabel : UnaryNat.Lab → Lab
  | .done => .order (.scan .eq)
  | l => .unary l

def orderLabel : BinaryOrder.Lab → Lab
  | .done o => if o = .gt then .no else .yes
  | l => .order l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .tally => moveB .count (.emit .A) some (fun _ => EmitSS.U) .tally (.unary (.emit .hv))
  | .unary l => mapS unaryEmb unaryLabel (UnaryNat.prog false l)
  | .order l => mapS orderEmb orderLabel (BinaryOrder.prog l)
  | .yes | .no => .halt

private theorem embeds_unary : Embeds unaryEmb unaryLabel (UnaryNat.prog false) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem embeds_order : Embeds orderEmb orderLabel BinaryOrder.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

abbrev component : Host.Comp where
  K := K
  Γ := Γ
  finΓ k := by cases k with | emit j => cases j <;> infer_instance | _ => infer_instance
  L := Lab
  prog := prog
  ks := [.count, .threshold] ++ (UnaryNat.component false).ks.map K.emit
  ks_nodup := by decide
  mem_ks k := by cases k with | emit j => cases j <;> decide | _ => decide

def emitSt (n : Nat) (o : List Bool) : (j : EmitSS.K) → List (EmitSS.Γ j)
  | .A => cnt EmitSS.U n
  | .O => o
  | _ => []

def layout (tokens limit : List Bool) (n : Nat) (o : List Bool) : (j : K) → List (Γ j)
  | .count => tokens
  | .threshold => limit
  | .emit j => emitSt n o j

abbrev init (tokens : List Bool) (t : Nat) : (j : K) → List (Γ j) :=
  layout tokens (encodeNat t) 0 []

private theorem tally_run (tokens limit : List Bool) (v : Bool) :
    ∃ w, RunLe prog (tokens.length + 1) ⟨some .tally, v, layout tokens limit 0 []⟩
      ⟨some (.unary (.emit .hv)), w, layout [] limit tokens.length []⟩ := by
  have hmap : tokens.map (fun _ => EmitSS.U) = cnt EmitSS.U tokens.length := by
    induction tokens with
    | nil => rfl
    | cons b tail ih => simp only [List.map_cons, List.length_cons, cnt_succ, ih]
  obtain ⟨w, S, h, ht, ha, hf⟩ := moveB_run (M := prog)
    (a := .count) (b := .emit .A) (d := some) (g := fun _ => EmitSS.U)
    (self := .tally) (next := .unary (.emit .hv)) rfl (by decide)
    tokens tokens [] v (layout tokens limit 0 []) (by simp [layout]) rfl rfl
  have he : S = layout [] limit tokens.length [] := by
    funext j
    cases j with
    | count => exact ht
    | threshold => exact hf _ (by decide) (by decide)
    | emit k =>
      cases k with
      | A => simpa [hmap, layout, emitSt] using ha
      | _ => exact hf _ (by decide) (by decide)
  exact ⟨w, he ▸ (h.le le_rfl)⟩

private theorem unary_run (n : Nat) (limit : List Bool) (v : Bool) :
    ∃ w, RunLe prog (710 * n + 306) ⟨some (.unary (.emit .hv)), v, layout [] limit n []⟩
      ⟨some (.order (.scan .eq)), w, layout [] limit 0 (encodeNat n)⟩ := by
  obtain ⟨w, U, h, ho, ha, hh, ht, hx, hr⟩ := UnaryNat.run_raw n [] v (emitSt n [])
    rfl rfl rfl rfl rfl
  have he : U = emitSt 0 (encodeNat n) := by
    funext j
    cases j with
    | A => exact ha
    | O => simpa [emitSt] using ho
    | H => exact hh
    | T => exact ht
    | X => exact hx
    | _ => exact hr _ (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [he] at h
  obtain ⟨S, h', hA, hF⟩ := runLe_embed unaryLabel embeds_unary h
    (S' := layout [] limit n []) (by intro k; exact (List.map_id _).symm)
  have hS : S = layout [] limit 0 (encodeNat n) := by
    funext j
    cases j with
    | emit k => exact (hA k).trans (List.map_id _)
    | _ => exact hF _ (by intro r e; cases e)
  exact ⟨w, hS ▸ h'⟩

private theorem order_run (n t : Nat) (v : Bool) :
    ∃ w, RunLe prog (n.size + t.size + 1)
      ⟨some (.order (.scan .eq)), v, layout [] (encodeNat t) 0 (encodeNat n)⟩
      ⟨some (if n ≤ t then .yes else .no), w, layout [] [] 0 []⟩ := by
  obtain ⟨w, h⟩ := BinaryOrder.run_encodeNat n t v
  obtain ⟨S, h', hA, hF⟩ := runLe_embed orderLabel embeds_order h
    (S' := layout [] (encodeNat t) 0 (encodeNat n))
    (by intro j; cases j <;> exact (List.map_id _).symm)
  have he : S = layout [] [] 0 [] := by
    funext j
    cases j with
    | count => exact hF _ (by intro k; cases k <;> decide)
    | threshold => exact hA .b
    | emit k =>
      cases k with
      | O => exact hA .a
      | _ => exact hF _ (by intro k; cases k <;> decide)
  have hn : (compare n t = .gt) ↔ ¬ n ≤ t := by rw [Nat.compare_eq_gt, Nat.not_le]
  rw [he] at h'
  by_cases hn' : n ≤ t
  · have hnot : compare n t ≠ .gt := fun h => hn.mp h hn'
    exact ⟨w, by simpa only [orderLabel, ite_eq_right hnot, ite_eq_left hn'] using h'⟩
  · have hgt := hn.mpr hn'
    exact ⟨w, by simpa only [orderLabel, hgt, ite_true, ite_eq_right hn'] using h'⟩

/- Every physical bit on `.count` contributes one unit. The `.threshold`
stack must contain the canonical `encodeNat t`; no loop counts to `t`.
Both verdicts leave every local stack empty. -/
theorem run (tokens : List Bool) (t : Nat) (v : Bool) :
    ∃ w, RunLe prog (712 * tokens.length + (encodeNat t).length + 308)
      ⟨some .tally, v, init tokens t⟩
      ⟨some (if tokens.length ≤ t then .yes else .no), w, layout [] [] 0 []⟩ := by
  obtain ⟨v₁, h₁⟩ := tally_run tokens (encodeNat t) v
  obtain ⟨v₂, h₂⟩ := unary_run tokens.length (encodeNat t) v₁
  obtain ⟨v₃, h₃⟩ := order_run tokens.length t v₂
  have hsize : tokens.length.size ≤ tokens.length := by
    rw [← BinaryNatEncoding.length_encodeNat]
    exact EmitSS.encodeNat_length_le _
  refine ⟨v₃, ((h₁.trans h₂).trans h₃).mono ?_⟩
  rw [BinaryNatEncoding.length_encodeNat]
  omega

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MoveBudget

end
