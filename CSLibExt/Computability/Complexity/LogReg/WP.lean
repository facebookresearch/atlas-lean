/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Weakest preconditions for log-space register programs

`WP x B p σ Q` says that the program `p`, started with registers `σ` on input `x`, terminates by
a run bounded by `B` (`Exec x B`) in a register file satisfying `Q`. This file proves rules that
build such specifications compositionally: consequence, one rule per primitive statement,
sequencing, branching, a while-loop rule with an invariant and a decreasing measure, and a
counting-loop rule that runs a body a given number of times while a register counts down.

The rules are in weakest-precondition form: the rule for `seq s u` asks for `WP` of `s` with
the postcondition `WP` of `u`, and the primitive rules ask for the postcondition of the updated
register file, so `refine` or `apply` with a rule leaves no metavariable for an intermediate
assertion. The rules follow the budgeted rules of ATLAS pull request #31655 for binary
register programs, with the step budgets dropped and register bounds added.

## Main definitions

* `Cslib.Complexity.LogReg.WP`: the weakest-precondition predicate.
* `Cslib.Complexity.LogReg.forLoop`: counting loops.
* `Cslib.Complexity.LogReg.reg`, `Cslib.Complexity.LogReg.seqFin`,
  `Cslib.Complexity.LogReg.constProg`: registers by number, sequences of `m` statements and
  programs writing a constant.

## Main results

* `Cslib.Complexity.LogReg.WP.seq`, `Cslib.Complexity.LogReg.WP.ite`: composition.
* `Cslib.Complexity.LogReg.WP.loop`: the while-loop rule.
* `Cslib.Complexity.LogReg.WP.forLoopI`: the counting-loop rule.
* `Cslib.Complexity.LogReg.wp_seqFin`, `Cslib.Complexity.LogReg.constProg_spec`: sequences and
  constants.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

open Function

/-- **Weakest precondition.** `WP x B p σ Q`: on input `x`, the program `p`, started with
registers `σ`, has a run bounded by `B` (`Exec x B p σ σ'`) ending in registers `σ'` that
satisfy `Q`. -/
def WP {R : ℕ} (x : List Bool) (B : ℕ) (p : Stmt R) (σ : Regs R) (Q : Regs R → Prop) : Prop :=
  ∃ σ', Exec x B p σ σ' ∧ Q σ'

/-- **Bounded updates.** If `Bdd B σ` and `v < B`, then `Bdd B (σ[i ↦ v])`. -/
theorem Bdd.update {R : ℕ} {B : ℕ} {σ : Regs R} (hσ : Bdd B σ) (i : Fin R) {v : ℕ}
    (hv : v < B) : Bdd B (Function.update σ i v) := by
  intro j
  by_cases hj : j = i
  · subst hj; rw [update_self]; exact hv
  · rw [update_of_ne hj]; exact hσ j

namespace WP

variable {R : ℕ} {x : List Bool} {B : ℕ} {p s u body : Stmt R} {σ σ' : Regs R}
  {Q Q' : Regs R → Prop}

/-- **From a run.** If `Exec x B p σ σ'` and `Q σ'`, then `WP x B p σ Q`. -/
theorem of_exec (he : Exec x B p σ σ') (hq : Q σ') : WP x B p σ Q := ⟨σ', he, hq⟩

/-- **Extracting a run.** If `WP x B p σ Q`, then some run `Exec x B p σ σ'` ends in `Q`. -/
theorem exists_exec (h : WP x B p σ Q) : ∃ σ', Exec x B p σ σ' ∧ Q σ' := h

/-- **The postcondition of the run.** If `WP x B p σ Q` and `Exec x B p σ σ'`, then `Q σ'`
(runs are deterministic). -/
theorem post_of_exec (h : WP x B p σ Q) (he : Exec x B p σ σ') : Q σ' := by
  obtain ⟨σ₁, he₁, hq⟩ := h
  exact he₁.det he ▸ hq

/-- **Consequence rule.** If `WP x B p σ Q` and `Q` implies `Q'`, then `WP x B p σ Q'`. -/
theorem mono (h : WP x B p σ Q) (hQ : ∀ σ', Q σ' → Q' σ') : WP x B p σ Q' := by
  obtain ⟨σ', he, hq⟩ := h
  exact ⟨σ', he, hQ σ' hq⟩

/-- **Bounded start.** If `WP x B p σ Q`, then `Bdd B σ`. -/
theorem bdd (h : WP x B p σ Q) : Bdd B σ := by
  obtain ⟨_, he, _⟩ := h
  exact he.bdd_left

/-- **Bounded end.** If `WP x B p σ Q`, then `WP x B p σ (fun σ' => Q σ' ∧ Bdd B σ')`. -/
theorem and_bdd (h : WP x B p σ Q) : WP x B p σ fun σ' => Q σ' ∧ Bdd B σ' := by
  obtain ⟨σ', he, hq⟩ := h
  exact ⟨σ', he, hq, he.bdd_right⟩

/-- **Conjunction.** If `WP x B p σ Q` and `WP x B p σ Q'`, then
`WP x B p σ (fun σ' => Q σ' ∧ Q' σ')`. -/
theorem and (h : WP x B p σ Q) (h' : WP x B p σ Q') : WP x B p σ fun σ' => Q σ' ∧ Q' σ' := by
  obtain ⟨σ₁, he, hq⟩ := h
  exact ⟨σ₁, he, hq, h'.post_of_exec he⟩

/-- **Empty statement.** If `Bdd B σ` and `Q σ`, then `WP x B skip σ Q`. -/
theorem skip (hσ : Bdd B σ) (h : Q σ) : WP x B .skip σ Q := ⟨σ, .skip hσ, h⟩

/-- **Primitive statements.** If `Bdd B σ`, `Bdd B (p.apply x σ)` and `Q (p.apply x σ)`, then
`WP x B (prim p) σ Q`. -/
theorem prim {p : Prim R} (hσ : Bdd B σ) (hσ' : Bdd B (p.apply x σ)) (h : Q (p.apply x σ)) :
    WP x B (.prim p) σ Q :=
  ⟨_, .prim hσ hσ', h⟩

/-- **Clearing.** If `Bdd B σ` and `Q (σ[i ↦ 0])`, then `WP x B (prim (zero i)) σ Q`. -/
theorem zero {i : Fin R} (hσ : Bdd B σ) (h : Q (update σ i 0)) :
    WP x B (.prim (.zero i)) σ Q :=
  prim hσ (hσ.update i (Nat.zero_lt_of_lt (hσ i))) h

/-- **Increment.** If `Bdd B σ`, `σ i + 1 < B` and `Q (σ[i ↦ σ i + 1])`, then
`WP x B (prim (inc i)) σ Q`. -/
theorem inc {i : Fin R} (hσ : Bdd B σ) (hv : σ i + 1 < B) (h : Q (update σ i (σ i + 1))) :
    WP x B (.prim (.inc i)) σ Q :=
  prim hσ (hσ.update i hv) h

/-- **Decrement.** If `Bdd B σ` and `Q (σ[i ↦ σ i ∸ 1])`, then `WP x B (prim (dec i)) σ Q`. -/
theorem dec {i : Fin R} (hσ : Bdd B σ) (h : Q (update σ i (σ i - 1))) :
    WP x B (.prim (.dec i)) σ Q :=
  prim hσ (hσ.update i (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hσ i))) h

/-- **Copy.** If `Bdd B σ` and `Q (σ[i ↦ σ j])`, then `WP x B (prim (copy i j)) σ Q`. -/
theorem copy {i j : Fin R} (hσ : Bdd B σ) (h : Q (update σ i (σ j))) :
    WP x B (.prim (.copy i j)) σ Q :=
  prim hσ (hσ.update i (hσ j)) h

/-- **Addition.** If `Bdd B σ`, `σ j + σ k < B` and `Q (σ[i ↦ σ j + σ k])`, then
`WP x B (prim (add i j k)) σ Q`. -/
theorem add {i j k : Fin R} (hσ : Bdd B σ) (hv : σ j + σ k < B)
    (h : Q (update σ i (σ j + σ k))) : WP x B (.prim (.add i j k)) σ Q :=
  prim hσ (hσ.update i hv) h

/-- **Truncated subtraction.** If `Bdd B σ` and `Q (σ[i ↦ σ j ∸ σ k])`, then
`WP x B (prim (sub i j k)) σ Q`. -/
theorem sub {i j k : Fin R} (hσ : Bdd B σ) (h : Q (update σ i (σ j - σ k))) :
    WP x B (.prim (.sub i j k)) σ Q :=
  prim hσ (hσ.update i (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hσ j))) h

/-- **Doubling.** If `Bdd B σ`, `2 σ i < B` and `Q (σ[i ↦ 2 σ i])`, then
`WP x B (prim (dbl i)) σ Q`. -/
theorem dbl {i : Fin R} (hσ : Bdd B σ) (hv : 2 * σ i < B) (h : Q (update σ i (2 * σ i))) :
    WP x B (.prim (.dbl i)) σ Q :=
  prim hσ (hσ.update i hv) h

/-- **Halving.** If `Bdd B σ` and `Q (σ[i ↦ ⌊σ i / 2⌋])`, then `WP x B (prim (half i)) σ Q`. -/
theorem half {i : Fin R} (hσ : Bdd B σ) (h : Q (update σ i (σ i / 2))) :
    WP x B (.prim (.half i)) σ Q :=
  prim hσ (hσ.update i (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hσ i))) h

/-- **Reading the input.** If `Bdd B σ`, `sym x (σ j) < B` and `Q (σ[i ↦ sym x (σ j)])`, then
`WP x B (prim (read i j)) σ Q`. -/
theorem read {i j : Fin R} (hσ : Bdd B σ) (hv : sym x (σ j) < B)
    (h : Q (update σ i (sym x (σ j)))) : WP x B (.prim (.read i j)) σ Q :=
  prim hσ (hσ.update i hv) h

/-- **Reading the length.** If `Bdd B σ`, `|x| < B` and `Q (σ[i ↦ |x|])`, then
`WP x B (prim (len i)) σ Q`. -/
theorem len {i : Fin R} (hσ : Bdd B σ) (hv : x.length < B) (h : Q (update σ i x.length)) :
    WP x B (.prim (.len i)) σ Q :=
  prim hσ (hσ.update i hv) h

/-- **Sequencing.** If `WP x B s σ (fun σ₁ => WP x B u σ₁ Q)`, then `WP x B (seq s u) σ Q`. -/
theorem seq (h : WP x B s σ fun σ₁ => WP x B u σ₁ Q) : WP x B (.seq s u) σ Q := by
  obtain ⟨σ₁, he₁, σ₂, he₂, hq⟩ := h
  exact ⟨σ₂, .seq he₁ he₂, hq⟩

/-- **Sequencing with an intermediate assertion.** If `WP x B s σ P` and every `σ₁` with `P σ₁`
satisfies `WP x B u σ₁ Q`, then `WP x B (seq s u) σ Q`. -/
theorem seq' {P : Regs R → Prop} (h₁ : WP x B s σ P) (h₂ : ∀ σ₁, P σ₁ → WP x B u σ₁ Q) :
    WP x B (.seq s u) σ Q :=
  seq (h₁.mono h₂)

/-- **Branching.** If `WP x B s σ Q` when `c.eval σ = true` and `WP x B u σ Q` when
`c.eval σ = false`, then `WP x B (ite c s u) σ Q`. -/
theorem ite {c : Cond R} (h₁ : c.eval σ = true → WP x B s σ Q)
    (h₂ : c.eval σ = false → WP x B u σ Q) : WP x B (.ite c s u) σ Q := by
  cases hc : c.eval σ
  · obtain ⟨σ', he, hq⟩ := h₂ hc
    exact ⟨σ', .iteFalse hc he, hq⟩
  · obtain ⟨σ', he, hq⟩ := h₁ hc
    exact ⟨σ', .iteTrue hc he, hq⟩

/-- **Branching on a true condition.** If `c.eval σ = true` and `WP x B s σ Q`, then
`WP x B (ite c s u) σ Q`. -/
theorem iteT {c : Cond R} (hc : c.eval σ = true) (h : WP x B s σ Q) :
    WP x B (.ite c s u) σ Q := by
  obtain ⟨σ', he, hq⟩ := h
  exact ⟨σ', .iteTrue hc he, hq⟩

/-- **Branching on a false condition.** If `c.eval σ = false` and `WP x B u σ Q`, then
`WP x B (ite c s u) σ Q`. -/
theorem iteF {c : Cond R} (hc : c.eval σ = false) (h : WP x B u σ Q) :
    WP x B (.ite c s u) σ Q := by
  obtain ⟨σ', he, hq⟩ := h
  exact ⟨σ', .iteFalse hc he, hq⟩

/-- **While loops.** Let `I` be an invariant and `μ` a measure such that from every bounded
state satisfying `I` and the condition `c`, the body ends in a state satisfying `I` with a
smaller measure. Then the loop, started in a bounded state satisfying `I`, ends in a state
satisfying `I` and falsifying `c`. -/
theorem loop {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ)
    (hbody : ∀ σ, Bdd B σ → I σ → c.eval σ = true →
      WP x B body σ fun σ' => I σ' ∧ μ σ' < μ σ)
    (hσ : Bdd B σ) (hI : I σ) :
    WP x B (.loop c body) σ fun σ' => I σ' ∧ c.eval σ' = false := by
  suffices H : ∀ m (σ : Regs R), μ σ ≤ m → Bdd B σ → I σ →
      WP x B (.loop c body) σ fun σ' => I σ' ∧ c.eval σ' = false from
    H _ σ (Nat.le_refl _) hσ hI
  intro m
  induction m with
  | zero =>
    intro σ hm hσ hI
    cases hc : c.eval σ
    · exact ⟨σ, .loopFalse hσ hc, hI, hc⟩
    · obtain ⟨_, _, _, hμ₁⟩ := hbody σ hσ hI hc
      omega
  | succ m ih =>
    intro σ hm hσ hI
    cases hc : c.eval σ
    · exact ⟨σ, .loopFalse hσ hc, hI, hc⟩
    · obtain ⟨σ₁, he₁, hI₁, hμ₁⟩ := hbody σ hσ hI hc
      obtain ⟨σ₂, he₂, hq⟩ := ih σ₁ (by omega) he₁.bdd_right hI₁
      exact ⟨σ₂, .loopTrue hc he₁ he₂, hq⟩

/-- **While loops, with a consequence.** `loop` followed by the weakening of its postcondition
to `Q`, for `Q` implied by the invariant and the failed condition. -/
theorem loop' {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ)
    (hbody : ∀ σ, Bdd B σ → I σ → c.eval σ = true →
      WP x B body σ fun σ' => I σ' ∧ μ σ' < μ σ)
    (hσ : Bdd B σ) (hI : I σ) (hQ : ∀ σ', I σ' → c.eval σ' = false → Q σ') :
    WP x B (.loop c body) σ Q :=
  (loop I μ hbody hσ hI).mono fun σ' h => hQ σ' h.1 h.2

end WP

/-- **Counting loops.** `forLoop z k body` runs `body` and then decrements register `k` while
`r_z < r_k`. With `z` holding `0`, it runs `body` once for each unit in `k`. -/
def forLoop {R : ℕ} (z k : Fin R) (body : Stmt R) : Stmt R :=
  .loop (.lt z k) (.seq body (.prim (.dec k)))

namespace WP

variable {R : ℕ} {x : List Bool} {B : ℕ} {body : Stmt R} {σ : Regs R}

/-- **Counting-loop rule.** Let `rep a σ` say that the register file `σ` represents the
abstract state `a`, insensitive to the counter `k`, and let `body`, in its `i`-th round for
every `i < n`, implement the step `F` from a bounded state with `r_z = 0` and `r_k > 0`, keeping
`r_k` and `r_z`. Then the loop, started in a bounded state representing `a` with `n` in `k` and
`0` in `z`, ends in a state representing `F^[n] a` with `0` in `k` and in `z`. -/
theorem forLoopI {α : Type*} {z k : Fin R} (hzk : z ≠ k) (rep : α → Regs R → Prop)
    (F : α → α) (n : ℕ) {a : α} (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < n, ∀ σ, Bdd B σ → rep (F^[i] a) σ → σ z = 0 → 0 < σ k →
      WP x B body σ fun σ' => rep (F (F^[i] a)) σ' ∧ σ' k = σ k ∧ σ' z = 0)
    (hσ : Bdd B σ) (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) :
    WP x B (forLoop z k body) σ fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 := by
  have key := WP.loop (x := x) (B := B) (body := .seq body (.prim (.dec k))) (c := .lt z k)
    (fun σ => σ k ≤ n ∧ rep (F^[n - σ k] a) σ ∧ σ z = 0) (fun σ => σ k)
    (fun σ hσ ⟨hle, hr, hz⟩ hc => by
      have hpos : 0 < σ k := by simpa [Cond.eval, hz] using hc
      refine WP.seq ((hbody _ (by omega) σ hσ hr hz hpos).and_bdd.mono
        fun σ₁ ⟨⟨hr₁, hk₁, hz₁⟩, hb₁⟩ => ?_)
      refine WP.dec hb₁ ?_
      have hn : n - (σ k - 1) = (n - σ k) + 1 := by omega
      refine ⟨⟨by simp only [update_self, hk₁]; omega, ?_,
        by rw [update_of_ne hzk, hz₁]⟩, by simp only [update_self, hk₁]; omega⟩
      simp only [update_self, hk₁, hn, iterate_succ_apply']
      exact hrep _ _ _ hr₁)
    hσ ⟨Nat.le_of_eq hk, by simpa [hk] using h0, hz⟩
  refine key.mono fun σ' ⟨⟨_, hr, hz'⟩, hc⟩ => ?_
  have h0' : σ' k = 0 := by simpa [Cond.eval, hz'] using hc
  exact ⟨by simpa [h0'] using hr, h0', hz'⟩

/-- **Counting-loop rule, uniform body.** `forLoopI` for a body that implements `F` on every
abstract state. -/
theorem forLoop {α : Type*} {z k : Fin R} (hzk : z ≠ k) (rep : α → Regs R → Prop)
    (F : α → α) (n : ℕ) {a : α} (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ a σ, Bdd B σ → rep a σ → σ z = 0 → 0 < σ k →
      WP x B body σ fun σ' => rep (F a) σ' ∧ σ' k = σ k ∧ σ' z = 0)
    (hσ : Bdd B σ) (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) :
    WP x B (LogReg.forLoop z k body) σ fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 :=
  forLoopI hzk rep F n hrep (fun _ _ σ => hbody _ σ) hσ h0 hk hz

/-- **Counting-loop rule, with a consequence.** `forLoopI` with `n` the initial contents of `k`
and the postcondition weakened to `Q`. -/
theorem forLoop' {α : Type*} {z k : Fin R} (hzk : z ≠ k) (rep : α → Regs R → Prop)
    (F : α → α) {a : α} {Q : Regs R → Prop} (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < σ k, ∀ τ, Bdd B τ → rep (F^[i] a) τ → τ z = 0 → 0 < τ k →
      WP x B body τ fun τ' => rep (F (F^[i] a)) τ' ∧ τ' k = τ k ∧ τ' z = 0)
    (hσ : Bdd B σ) (h0 : rep a σ) (hz : σ z = 0)
    (hQ : ∀ σ', rep (F^[σ k] a) σ' → σ' k = 0 → σ' z = 0 → Q σ') :
    WP x B (LogReg.forLoop z k body) σ Q :=
  (forLoopI hzk rep F (σ k) hrep hbody hσ h0 rfl hz).mono fun σ' h => hQ σ' h.1 h.2.1 h.2.2

end WP

/-! ### Registers by number, sequences and constants -/

/-- **Registers by number.** Register number `i` of a file of `R` registers: `i mod R`. -/
def reg {R : ℕ} [NeZero R] (i : ℕ) : Fin R := Fin.ofNat R i

section Reg

variable {R : ℕ} [NeZero R]

/-- **Numbers of registers.** If `i < R`, then `reg i` is register `i`. -/
theorem reg_val {i : ℕ} (h : i < R) : (reg i : Fin R).val = i := by
  simp [reg, Nat.mod_eq_of_lt h]

/-- **Distinct registers.** If `i, j < R` and `i ≠ j`, then `reg i ≠ reg j`. -/
theorem reg_ne {i j : ℕ} (hi : i < R) (hj : j < R) (h : i ≠ j) : (reg i : Fin R) ≠ reg j :=
  fun e => h (by rw [← reg_val hi, ← reg_val hj, e])

/-- **Updates of other registers.** If `i, j < R` and `j ≠ i`, then writing register `i` keeps
register `j`. -/
theorem update_reg_ne (σ : Regs R) {i j : ℕ} (hi : i < R) (hj : j < R) (h : j ≠ i) (v : ℕ) :
    update σ (reg i) v (reg j) = σ (reg j) :=
  update_of_ne (reg_ne hj hi h) _ _

end Reg

/-- **Sequences of `m` statements.** `seqFin m s` runs `s 0`, `s 1`, …, `s (m - 1)` in order. -/
def seqFin {R : ℕ} : (m : ℕ) → (Fin m → Stmt R) → Stmt R
  | 0, _ => .skip
  | m + 1, s => .seq (seqFin m fun j => s j.castSucc) (s (Fin.last m))

/-- **Sequences with an indexed invariant.** If each `s j` leads from a state satisfying `I j`
to one satisfying `I (j + 1)`, then `seqFin m s` leads from a bounded state satisfying `I 0` to
one satisfying `I m`. -/
theorem wp_seqFin {R : ℕ} {x : List Bool} {B : ℕ} (I : ℕ → Regs R → Prop) :
    ∀ (m : ℕ) (s : Fin m → Stmt R) (σ : Regs R),
      (∀ (j : Fin m) τ, I j τ → WP x B (s j) τ (I (j + 1))) → Bdd B σ → I 0 σ →
        WP x B (seqFin m s) σ (I m)
  | 0, _, _, _, hσ, h0 => WP.skip hσ h0
  | m + 1, s, σ, h, hσ, h0 =>
      WP.seq ((wp_seqFin I m (fun j => s j.castSucc) σ (fun j τ hτ => h j.castSucc τ hτ) hσ
        h0).mono fun τ hτ => h (Fin.last m) τ hτ)

/-- **Constants.** `constProg o c` writes `c` to register `o` in binary, most significant bit
first: it writes `⌊c / 2⌋`, doubles it and adds the last bit. -/
def constProg {R : ℕ} [NeZero R] (o : ℕ) (c : ℕ) : Stmt R :=
  if h : c = 0 then .prim (.zero (reg o))
  else if c % 2 = 1 then
    .seq (constProg o (c / 2)) (.seq (.prim (.dbl (reg o))) (.prim (.inc (reg o))))
  else .seq (constProg o (c / 2)) (.prim (.dbl (reg o)))
termination_by c
decreasing_by all_goals omega

/-- **Correctness of constants.** If `Bdd B σ` and `c < B`, then `constProg o c` ends in
`σ[o ↦ c]`. -/
theorem constProg_spec {R : ℕ} [NeZero R] {x : List Bool} {B : ℕ} (o c : ℕ) :
    ∀ σ : Regs R, Bdd B σ → c < B → WP x B (constProg o c) σ (· = update σ (reg o) c) := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro σ hσ hc
  rw [constProg]
  split_ifs with h0 hodd
  · subst h0
    exact WP.zero hσ rfl
  all_goals have hh := ih (c / 2) (by omega) σ hσ (by omega)
  all_goals have hb1 : Bdd B (update σ (reg o) (c / 2)) := hσ.update _ (by omega)
  · refine WP.seq (hh.mono fun σ₁ h₁ => ?_)
    subst h₁
    refine WP.seq (WP.dbl hb1 (by rw [update_self]; omega) ?_)
    simp only [update_self, update_idem]
    refine WP.inc (hσ.update _ (by omega)) (by rw [update_self]; omega) ?_
    simp only [update_self, update_idem]
    congr 1
    omega
  · refine WP.seq (hh.mono fun σ₁ h₁ => ?_)
    subst h₁
    refine WP.dbl hb1 (by rw [update_self]; omega) ?_
    simp only [update_self, update_idem]
    congr 1
    omega

end Cslib.Complexity.LogReg
