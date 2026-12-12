/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Compile.Machine

/-!
# One instruction of the register machine

From a configuration that represents a register file `σ` with registers of at most `B` bits
(`Good`), the register machine executes the instruction at an address in at most `8 B + 8`
steps: a statement updates its target register (`prim_run`), a condition jumps on its value
(`cond_run`).
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.Compile

open Turing Function MetaMathlibExt.TM2Program

/-- **Stack contents of the register machine.** -/
abbrev Stks (R : ℕ) := ∀ k : Stk R, List (BΓ (Stk R) k)

variable {R N : ℕ} {G : ℕ → Option (Ins R)} {iIn iOut : Fin R}

/-- **Stacks representing a register file.** Register `i` holds a bit list of value `σ i` and
at most `B` bits, and the operand, scratch, input and output stacks are empty. -/
structure Good (S : Stks R) (σ : Regs R) (B : ℕ) : Prop where
  val : ∀ i, bv (S (.reg i)) = σ i
  len : ∀ i, (S (.reg i)).length ≤ B
  eA : S .A = []
  eB : S .B = []
  eT : S .T = []
  eX : S .X = []
  eO : S .O = []

/-- **Representations allow longer registers.** A representation with registers of at most `B` bits
has registers of at most any `B' ≥ B` bits. -/
theorem Good.mono {S : Stks R} {σ : Regs R} {B B' : ℕ} (h : Good S σ B) (hB : B ≤ B') :
    Good S σ B' :=
  ⟨h.val, fun i => (h.len i).trans hB, h.eA, h.eB, h.eT, h.eX, h.eO⟩

/-! ### The program at the labels of an instruction -/

section Eqns

variable {p : Fin (N + 1)} {ins : Ins R}

/-- **Copying the first operand, first pass.** -/
theorem mprog_cpA1 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpA1 p) =
      moveB (Γ := BΓ (Stk R)) (.reg ins.j) .T some id (.cpA1 p) (.cpA2 p) := by
  simp [mprog, hG]

/-- **Copying the first operand, second pass.** -/
theorem mprog_cpA2 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpA2 p) = move2 .T (.reg ins.j) .A (.cpA2 p) (.cpB1 p) := by
  simp [mprog, hG]

/-- **Copying the second operand, first pass.** -/
theorem mprog_cpB1 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpB1 p) =
      moveB (Γ := BΓ (Stk R)) (.reg ins.k) .T some id (.cpB1 p) (.cpB2 p) := by
  simp [mprog, hG]

/-- **Copying the second operand, second pass.** -/
theorem mprog_cpB2 (hG : G p.val = some ins) :
    mprog N G iIn iOut (.cpB2 p) = move2 .T (.reg ins.k) .B (.cpB2 p) (.tr p (start ins.op)) := by
  simp [mprog, hG]

/-- **The transducer of an instruction.** -/
theorem mprog_tr (hG : G p.val = some ins) (q : Q) :
    mprog N G iIn iOut (.tr p q) = readAB .A .B (trAct ins.op q .T (exitL p ins) (Lab.tr p)) := by
  simp [mprog, hG]

end Eqns

/-! ### Copying the operands -/

/-- **A bit list is its own bit block.** -/
theorem isBitBlock_self (l : List Bool) : IsBitBlock (α := Bool) some l l := by
  simp [IsBitBlock]

/-- **Copying the operands.** From `cpA1 p`, with the operand and scratch stacks empty, the
machine copies the first operand register onto `A` and the second onto `B` and reaches the
transducer of the instruction in its start state, every other stack unchanged. -/
theorem copy_run {p : Fin (N + 1)} {ins : Ins R} (hG : G p.val = some ins) {S : Stks R}
    (hA : S .A = []) (hB : S .B = []) (hT : S .T = []) (v : Bool) :
    ∃ v' S', Run (mprog N G iIn iOut)
      (2 * ((S (.reg ins.j)).length + 1) + 2 * ((S (.reg ins.k)).length + 1))
      ⟨some (.cpA1 p), v, S⟩ ⟨some (.tr p (start ins.op)), v', S'⟩ ∧
      S' .A = S (.reg ins.j) ∧ S' .B = S (.reg ins.k) ∧ S' .T = [] ∧
      ∀ k, k ≠ .A → k ≠ .B → S' k = S k := by
  set xs := S (.reg ins.j) with hxs
  obtain ⟨v₁, S₁, r₁, h1a, h1b, h1k⟩ := moveB_run (mprog_cpA1 (iIn := iIn) (iOut := iOut) hG)
    (by simp) xs xs [] v S (by simp [xs]) (isBitBlock_self xs) rfl
  obtain ⟨v₂, S₂, r₂, h2a, h2b, h2c, h2k⟩ := move2_run (mprog_cpA2 (iIn := iIn) (iOut := iOut) hG)
    (by simp) (by simp) (by simp) xs.reverse v₁ S₁ (by rw [h1b, hT]; simp)
  have e₂ : ∀ k, k ≠ .A → k ≠ .T → S₂ k = S k := by
    intro k hkA hkT
    by_cases hkj : k = .reg ins.j
    · subst hkj; rw [h2b, h1a]; simp [xs]
    · rw [h2k k hkT hkj hkA, h1k k hkj hkT]
  have hys : S₂ (.reg ins.k) = S (.reg ins.k) := e₂ _ (by simp) (by simp)
  set ys := S (.reg ins.k) with hys'
  obtain ⟨v₃, S₃, r₃, h3a, h3b, h3k⟩ := moveB_run (mprog_cpB1 (iIn := iIn) (iOut := iOut) hG)
    (by simp) ys ys [] v₂ S₂ (by simp [hys]) (isBitBlock_self ys) rfl
  obtain ⟨v₄, S₄, r₄, h4a, h4b, h4c, h4k⟩ := move2_run (mprog_cpB2 (iIn := iIn) (iOut := iOut) hG)
    (by simp) (by simp) (by simp) ys.reverse v₃ S₃ (by rw [h3b, h2a]; simp)
  refine ⟨v₄, S₄, ((r₁.trans r₂).trans (r₃.trans r₄)).of_eq (by simp; omega), ?_, ?_, h4a, ?_⟩
  · rw [h4k _ (by simp) (by simp) (by simp), h3k _ (by simp) (by simp), h2c, h1k _ (by simp)
      (by simp), hA]
    simp
  · rw [h4c, h3k _ (by simp) (by simp), e₂ _ (by simp) (by simp), hB]; simp
  · intro k hkA hkB
    by_cases hkT : k = .T
    · subst hkT; rw [h4a, hT]
    by_cases hkk : k = .reg ins.k
    · subst hkk; rw [h4b, h3a]; simp [ys]
    · rw [h4k k hkT hkk hkB, h3k k hkk hkT, e₂ k hkA hkT]

section Prim

variable {p : Fin (N + 1)} {op : Op} {i j k : Fin R} {next : ℕ}

/-- **Clearing the target register of a statement.** -/
theorem mprog_clr (hG : G p.val = some (.prim op i j k next)) (r : Bool) :
    mprog N G iIn iOut (.clr p r) = drain (.reg i) (.clr p r) (if r then .mv p else .drT p) := by
  simp [mprog, hG]

/-- **Writing the result of a statement into its target register.** -/
theorem mprog_mv (hG : G p.val = some (.prim op i j k next)) :
    mprog N G iIn iOut (.mv p) =
      moveB (Γ := BΓ (Stk R)) .T (.reg i) some id (.mv p) (.cpA1 (toPc N next)) := by
  simp [mprog, hG]

/-- **Dropping a rejected result.** -/
theorem mprog_drT (hG : G p.val = some (.prim op i j k next)) :
    mprog N G iIn iOut (.drT p) = drain .T (.drT p) (.cpA1 (toPc N next)) := by
  simp [mprog, hG]

/-- **A statement instruction.** From `cpA1 p`, where the instruction at `p` applies `op` to
registers `j` and `k` and writes register `i`, the machine reaches the successor address within
`8 B + 8` steps with register `i` updated to `val`, provided the transducer of `op` computes
`val` (with truncation to zero when it rejects). Each register then has at most `B + 1` bits. -/
theorem prim_run (hG : G p.val = some (.prim op i j k next)) {S : Stks R} {σ : Regs R} {B : ℕ}
    (hS : Good S σ B) (val : ℕ)
    (hval : ∀ a b : List Bool, bv a = σ j → bv b = σ k →
      bv (if (trun op (start op) (zipO a b)).2 then (trun op (start op) (zipO a b)).1
        else []) = val)
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (8 * B + 8) ⟨some (.cpA1 p), v, S⟩
      ⟨some (.cpA1 (toPc N next)), v', S'⟩ ∧ Good S' (update σ i val) (B + 1) := by
  obtain ⟨v₁, S₁, r₁, h1A, h1B, h1T, h1k⟩ :=
    copy_run (iIn := iIn) (iOut := iOut) hG hS.eA hS.eB hS.eT v
  simp only [Ins.j, Ins.k, Ins.op] at r₁ h1A h1B
  set a := S (.reg j) with ha
  set b := S (.reg k) with hb
  set o := trun op (start op) (zipO a b) with ho
  have hM : ∀ q, mprog N G iIn iOut (.tr p q) =
      readAB .A .B (trAct op q .T (fun r => .clr p r) (Lab.tr p)) := fun q => mprog_tr hG q
  obtain ⟨v₂, S₂, r₂, h2A, h2B, h2T, h2k⟩ := trLoop_run (M := mprog N G iIn iOut) (A := .A)
    (B := .B) (T := .T) (by simp) (by simp) (by simp) hM (zipO a b) a b (start op)
    v₁ S₁ rfl h1A h1B
  rw [← ho] at h2T
  have hreg : ∀ i', S₂ (.reg i') = S (.reg i') := fun i' => by
    rw [h2k _ (by simp) (by simp) (by simp), h1k _ (by simp) (by simp)]
  have hlenz : (zipO a b).length ≤ B := by
    rw [length_zipO]; exact max_le (hS.len j) (hS.len k)
  have hlo : o.1.length ≤ B + 1 := (length_trun_le _ _ _).trans (by omega)
  have hval' := hval a b (hS.val j) (hS.val k)
  have hc1 : 2 * (a.length + 1) + 2 * (b.length + 1) ≤ 4 * B + 4 := by
    have h1 : a.length ≤ B := hS.len j
    have h2 : b.length ≤ B := hS.len k
    omega
  obtain ⟨v₃, S₃, r₃, h3a, h3k⟩ := drain_run (mprog_clr (iIn := iIn) (iOut := iOut) hG o.2)
    (S₂ (.reg i)) v₂ S₂ rfl
  have hT3 : S₃ .T = o.1.reverse := by rw [h3k _ (by simp), h2T, h1T]; simp
  have h3o : ∀ k', k' ≠ .A → k' ≠ .B → k' ≠ .T → k' ≠ .reg i → S₃ k' = S k' :=
    fun k' kA kB kT ki => by rw [h3k _ ki, h2k _ kA kB kT, h1k _ kA kB]
  have hlen3 : (S₂ (.reg i)).length ≤ B := by rw [hreg]; exact hS.len i
  have fin : ∀ S₄ : Stks R, S₄ .T = [] → (∀ k', k' ≠ .T → k' ≠ .reg i → S₄ k' = S₃ k') →
      bv (S₄ (.reg i)) = val → (S₄ (.reg i)).length ≤ B + 1 →
      Good S₄ (update σ i val) (B + 1) := by
    intro S₄ h4T h4k hv hl
    refine ⟨fun i' => ?_, fun i' => ?_, ?_, ?_, h4T, ?_, ?_⟩
    · by_cases hi : i' = i
      · subst hi; rw [hv, update_self]
      · have hne : (Stk.reg i' : Stk R) ≠ .reg i := by simpa using hi
        rw [update_of_ne hi, h4k _ (by simp) hne, h3o _ (by simp) (by simp) (by simp) hne,
          hS.val]
    · by_cases hi : i' = i
      · subst hi; exact hl
      · have hne : (Stk.reg i' : Stk R) ≠ .reg i := by simpa using hi
        rw [h4k _ (by simp) hne, h3o _ (by simp) (by simp) (by simp) hne]
        exact (hS.len i').trans (Nat.le_succ B)
    · rw [h4k _ (by simp) (by simp), h3k _ (by simp), h2A]
    · rw [h4k _ (by simp) (by simp), h3k _ (by simp), h2B]
    · rw [h4k _ (by simp) (by simp), h3o _ (by simp) (by simp) (by simp) (by simp), hS.eX]
    · rw [h4k _ (by simp) (by simp), h3o _ (by simp) (by simp) (by simp) (by simp), hS.eO]
  have r₂' : Run (mprog N G iIn iOut) ((zipO a b).length + 1) ⟨some (.tr p (start op)), v₁, S₁⟩
      ⟨some (.clr p o.2), v₂, S₂⟩ := r₂
  cases hr : o.2 with
  | true =>
      rw [hr, ite_eq_left rfl] at r₃
      rw [hr] at r₂'
      rw [hr] at hval'
      obtain ⟨v₄, S₄, r₄, h4a, h4b, h4k⟩ := moveB_run (mprog_mv (iIn := iIn) (iOut := iOut) hG)
        (by simp) o.1.reverse o.1.reverse [] v₃ S₃ (by simp [hT3]) (isBitBlock_self _) rfl
      have h4i : S₄ (.reg i) = o.1 := by rw [h4b, h3a]; simp
      refine ⟨v₄, S₄, Run.le (((r₁.trans r₂').trans r₃).trans r₄) ?_,
        fin S₄ h4a (fun k' k1 k2 => h4k k' k1 k2) (by rw [h4i]; simpa using hval')
        (by rw [h4i]; exact hlo)⟩
      simp only [List.length_reverse]
      omega
  | false =>
      rw [hr, ite_eq_right (by simp)] at r₃
      rw [hr] at r₂'
      rw [hr] at hval'
      obtain ⟨v₄, S₄, r₄, h4a, h4k⟩ := drain_run (mprog_drT (iIn := iIn) (iOut := iOut) hG)
        o.1.reverse v₃ S₃ hT3
      have h4i : S₄ (.reg i) = [] := by rw [h4k _ (by simp), h3a]
      refine ⟨v₄, S₄, Run.le (((r₁.trans r₂').trans r₃).trans r₄) ?_,
        fin S₄ h4a (fun k' k1 _ => h4k k' k1) (by rw [h4i]; simpa using hval')
        (by rw [h4i]; simp)⟩
      simp only [List.length_reverse]
      omega

end Prim

/-- **A condition instruction.** From `cpA1 p`, where the instruction at `p` evaluates `op` on
registers `j` and `k` and jumps to `tt` or `ff`, the machine reaches `tt` if the condition holds
and `ff` otherwise within `8 B + 8` steps, with the same register file. -/
theorem cond_run {p : Fin (N + 1)} {op : Op} {j k : Fin R} {tt ff : ℕ}
    (hG : G p.val = some (.cond op j k tt ff)) {S : Stks R} {σ : Regs R} {B : ℕ}
    (hS : Good S σ B) (c : Bool)
    (hc : ∀ a b : List Bool, bv a = σ j → bv b = σ k → trun op (start op) (zipO a b) = ([], c))
    (v : Bool) :
    ∃ v' S', RunLe (mprog N G iIn iOut) (8 * B + 8) ⟨some (.cpA1 p), v, S⟩
      ⟨some (.cpA1 (toPc N (if c then tt else ff))), v', S'⟩ ∧ Good S' σ B := by
  obtain ⟨v₁, S₁, r₁, h1A, h1B, h1T, h1k⟩ :=
    copy_run (iIn := iIn) (iOut := iOut) hG hS.eA hS.eB hS.eT v
  simp only [Ins.j, Ins.k, Ins.op] at r₁ h1A h1B
  set a := S (.reg j) with ha
  set b := S (.reg k) with hb
  have hM : ∀ q, mprog N G iIn iOut (.tr p q) = readAB .A .B
      (trAct op q .T (fun r => .cpA1 (toPc N (if r then tt else ff))) (Lab.tr p)) :=
    fun q => mprog_tr hG q
  obtain ⟨v₂, S₂, r₂, h2A, h2B, h2T, h2k⟩ := trLoop_run (M := mprog N G iIn iOut) (A := .A)
    (B := .B) (T := .T) (by simp) (by simp) (by simp) hM (zipO a b) a b (start op)
    v₁ S₁ rfl h1A h1B
  have hcab := hc a b (hS.val j) (hS.val k)
  rw [hcab] at r₂ h2T
  have hlenz : (zipO a b).length ≤ B := by
    rw [length_zipO]; exact max_le (hS.len j) (hS.len k)
  have hc1 : 2 * (a.length + 1) + 2 * (b.length + 1) ≤ 4 * B + 4 := by
    have h1 : a.length ≤ B := hS.len j
    have h2 : b.length ≤ B := hS.len k
    omega
  have h2o : ∀ k', k' ≠ .A → k' ≠ .B → k' ≠ .T → S₂ k' = S k' :=
    fun k' kA kB kT => by rw [h2k _ kA kB kT, h1k _ kA kB]
  refine ⟨v₂, S₂, Run.le (r₁.trans (r₂.of_eq rfl)) (by omega), ⟨fun i => ?_, fun i => ?_, h2A, h2B,
    by rw [h2T, h1T]; rfl, ?_, ?_⟩⟩
  · rw [h2o _ (by simp) (by simp) (by simp), hS.val]
  · rw [h2o _ (by simp) (by simp) (by simp)]; exact hS.len i
  · rw [h2o _ (by simp) (by simp) (by simp), hS.eX]
  · rw [h2o _ (by simp) (by simp) (by simp), hS.eO]

/-- **The halting address.** At an address without an instruction the machine goes to the
output phase in one step. -/
theorem halt_run {p : Fin (N + 1)} (hG : G p.val = none) (v : Bool) (S : Stks R) :
    Run (mprog N G iIn iOut) 1 ⟨some (.cpA1 p), v, S⟩ ⟨some .out, v, S⟩ :=
  Run.single (by simp [mprog, hG])

end Cslib.Complexity.BinReg.Compile
