/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import CSLibExt.Computability.Complexity.BinReg.Lib.Tactic

/-!
# Budgeted total-correctness specifications for binary register programs

`WP p σ T Q` says that the program `p`, started with registers `σ`, terminates within at most
`T` steps in a register file satisfying `Q`. This file proves the rules that build such
specifications compositionally: one rule per primitive statement, sequencing, branching, a
while-loop rule with an invariant and a decreasing measure, and a counting-loop rule that runs
a body a given number of times while a register counts down.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Budgeted weakest precondition.** `WP p σ T Q`: the program `p`, started with registers `σ`,
terminates within at most `T` steps with registers satisfying `Q`. -/
def WP {R : ℕ} (p : Stmt R) (σ : Regs R) (T : ℕ) (Q : Regs R → Prop) : Prop :=
  ∃ σ' t, Exec p σ σ' t ∧ t ≤ T ∧ Q σ'

namespace WP

variable {R : ℕ} {p s u body : Stmt R} {σ : Regs R} {T T' : ℕ} {Q Q' : Regs R → Prop}

/-- **Consequence rule.** A specification survives a larger budget and a weaker
postcondition. -/
theorem mono (h : WP p σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') : WP p σ T' Q' := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t, he, ht.trans hT, hQ σ' hq⟩

/-- **Budget weakening.** -/
theorem le (h : WP p σ T Q) (hT : T ≤ T') : WP p σ T' Q := h.mono hT fun _ h => h

/-- **Postcondition weakening.** -/
theorem post (h : WP p σ T Q) (hQ : ∀ σ', Q σ' → Q' σ') : WP p σ T Q' := h.mono le_rfl hQ

theorem zero (i : Fin R) (h : Q (update σ i 0)) : WP (.zero i) σ 1 Q :=
  ⟨_, 1, .zero i σ, le_rfl, h⟩

theorem inc (i : Fin R) (h : Q (update σ i (σ i + 1))) : WP (.inc i) σ 1 Q :=
  ⟨_, 1, .inc i σ, le_rfl, h⟩

theorem copy (i j : Fin R) (h : Q (update σ i (σ j))) : WP (.copy i j) σ 1 Q :=
  ⟨_, 1, .copy i j σ, le_rfl, h⟩

theorem add (i j k : Fin R) (h : Q (update σ i (σ j + σ k))) : WP (.add i j k) σ 1 Q :=
  ⟨_, 1, .add i j k σ, le_rfl, h⟩

theorem sub (i j k : Fin R) (h : Q (update σ i (σ j - σ k))) : WP (.sub i j k) σ 1 Q :=
  ⟨_, 1, .sub i j k σ, le_rfl, h⟩

theorem dbl (i : Fin R) (h : Q (update σ i (2 * σ i))) : WP (.dbl i) σ 1 Q :=
  ⟨_, 1, .dbl i σ, le_rfl, h⟩

theorem half (i : Fin R) (h : Q (update σ i (σ i / 2))) : WP (.half i) σ 1 Q :=
  ⟨_, 1, .half i σ, le_rfl, h⟩

theorem zero' (i : Fin R) : WP (.zero i) σ 1 (· = update σ i 0) := zero i rfl

theorem inc' (i : Fin R) : WP (.inc i) σ 1 (· = update σ i (σ i + 1)) := inc i rfl

theorem copy' (i j : Fin R) : WP (.copy i j) σ 1 (· = update σ i (σ j)) := copy i j rfl

theorem add' (i j k : Fin R) : WP (.add i j k) σ 1 (· = update σ i (σ j + σ k)) := add i j k rfl

theorem sub' (i j k : Fin R) : WP (.sub i j k) σ 1 (· = update σ i (σ j - σ k)) := sub i j k rfl

theorem dbl' (i : Fin R) : WP (.dbl i) σ 1 (· = update σ i (2 * σ i)) := dbl i rfl

theorem half' (i : Fin R) : WP (.half i) σ 1 (· = update σ i (σ i / 2)) := half i rfl

/-- **Sequencing.** The budgets add up. -/
theorem seq {T₁ T₂ : ℕ} {P : Regs R → Prop} (h₁ : WP s σ T₁ P)
    (h₂ : ∀ σ₁, P σ₁ → WP u σ₁ T₂ Q) : WP (.seq s u) σ (T₁ + T₂) Q := by
  obtain ⟨σ₁, t₁, he₁, ht₁, hp⟩ := h₁
  obtain ⟨σ₂, t₂, he₂, ht₂, hq⟩ := h₂ σ₁ hp
  exact ⟨σ₂, t₁ + t₂, .seq he₁ he₂, by omega, hq⟩

/-- **Branching.** The budget is the sum of both branches' budgets plus one. -/
theorem ite {c : Cond R} {T₁ T₂ : ℕ} (h₁ : c.eval σ = true → WP s σ T₁ Q)
    (h₂ : c.eval σ = false → WP u σ T₂ Q) : WP (.ite c s u) σ (T₁ + T₂ + 1) Q := by
  cases hc : c.eval σ
  · obtain ⟨σ', t, he, ht, hq⟩ := h₂ hc
    exact ⟨σ', t + 1, .iteFalse hc he, by omega, hq⟩
  · obtain ⟨σ', t, he, ht, hq⟩ := h₁ hc
    exact ⟨σ', t + 1, .iteTrue hc he, by omega, hq⟩

/-- **Branching on a true condition.** -/
theorem iteT {c : Cond R} (hc : c.eval σ = true) (h : WP s σ T Q) :
    WP (.ite c s u) σ (T + 1) Q := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t + 1, .iteTrue hc he, by omega, hq⟩

/-- **Branching on a false condition.** -/
theorem iteF {c : Cond R} (hc : c.eval σ = false) (h : WP u σ T Q) :
    WP (.ite c s u) σ (T + 1) Q := by
  obtain ⟨σ', t, he, ht, hq⟩ := h
  exact ⟨σ', t + 1, .iteFalse hc he, by omega, hq⟩

/-- **While loops.** If from every state satisfying the invariant `I` and the loop condition the
body runs within `Tb` steps, keeps `I` and decreases the measure `μ`, then the loop, started in a
state satisfying `I` with measure at most `K`, ends within `(K + 1) * (Tb + 1)` steps in a state
satisfying `I` and falsifying the condition. -/
theorem loop {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ) (K Tb : ℕ)
    (hbody : ∀ σ, I σ → c.eval σ = true → WP body σ Tb fun σ' => I σ' ∧ μ σ' < μ σ)
    (hI : I σ) (hμ : μ σ ≤ K) :
    WP (.loop c body) σ ((K + 1) * (Tb + 1)) fun σ' => I σ' ∧ c.eval σ' = false := by
  induction K generalizing σ with
  | zero =>
    cases hc : c.eval σ
    · exact ⟨σ, 1, .loopFalse hc, by omega, hI, hc⟩
    · obtain ⟨σ₁, t₁, he₁, ht₁, hI₁, hμ₁⟩ := hbody σ hI hc
      omega
  | succ K ih =>
    cases hc : c.eval σ
    · exact ⟨σ, 1, .loopFalse hc, by nlinarith, hI, hc⟩
    · obtain ⟨σ₁, t₁, he₁, ht₁, hI₁, hμ₁⟩ := hbody σ hI hc
      obtain ⟨σ₂, t₂, he₂, ht₂, hq⟩ := ih hI₁ (by omega)
      exact ⟨σ₂, t₁ + t₂ + 1, .loopTrue hc he₁ he₂, by nlinarith, hq⟩

/-- **While loops, with a consequence.** `loop` followed by a weakening of its
postcondition. -/
theorem loop' {c : Cond R} (I : Regs R → Prop) (μ : Regs R → ℕ) (K Tb : ℕ)
    (hbody : ∀ σ, I σ → c.eval σ = true → WP body σ Tb fun σ' => I σ' ∧ μ σ' < μ σ)
    (hI : I σ) (hμ : μ σ ≤ K) (hQ : ∀ σ', I σ' → c.eval σ' = false → Q σ') :
    WP (.loop c body) σ ((K + 1) * (Tb + 1)) Q :=
  (loop I μ K Tb hbody hI hμ).post fun σ' h => hQ σ' h.1 h.2

/-- **Extracting a run.** -/
theorem exists_exec (h : WP p σ T Q) : ∃ σ' t, Exec p σ σ' t ∧ t ≤ T ∧ Q σ' := h

end WP

/-- **Counting loops.** `forLoop z o k body` runs `body` and then decrements register `k` (by the
contents of register `o`) while register `z` is less than register `k`. With `z` holding `0` and
`o` holding `1`, it runs `body` once for each unit in `k`. -/
def forLoop {R : ℕ} (z o k : Fin R) (body : Stmt R) : Stmt R :=
  .loop (.lt z k) (.seq body (.sub k k o))

namespace WP

variable {R : ℕ} {body : Stmt R} {σ : Regs R}

/-- **Counting-loop rule.** Let `rep a σ` say that the register file `σ` represents the abstract
state `a`, insensitive to the counter `k`, and let `body` implement the step `F` without
touching `k`, `z` or `o` in the `i`-th round for every `i < n`. Then the loop started with `n`
in `k` represents `F^[n] a` at the end, within `(n + 1) * (Tb + 2)` steps. -/
theorem forLoopI {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb n : ℕ) {a : α}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < n, ∀ σ, rep (F^[i] a) σ → σ z = 0 → σ o = 1 → 0 < σ k →
      WP body σ Tb fun σ' => rep (F (F^[i] a)) σ' ∧ σ' k = σ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) (ho : σ o = 1) :
    WP (BinReg.forLoop z o k body) σ ((n + 1) * (Tb + 2))
      fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 ∧ σ' o = 1 := by
  have key := WP.loop (body := .seq body (.sub k k o)) (c := .lt z k)
    (fun σ => σ k ≤ n ∧ rep (F^[n - σ k] a) σ ∧ σ z = 0 ∧ σ o = 1) (fun σ => σ k) n (Tb + 1)
    (fun σ ⟨hle, hr, hz, ho⟩ hc => by
      have hpos : 0 < σ k := by simpa [Cond.eval, hz] using hc
      refine WP.seq (hbody _ (by omega) σ hr hz ho hpos) fun σ₁ ⟨hr₁, hk₁, hz₁, ho₁⟩ => ?_
      refine WP.sub k k o ?_
      have : n - (σ k - 1) = (n - σ k) + 1 := by omega
      refine ⟨⟨by simp; omega, ?_, by simp [update_of_ne hzk, hz₁],
        by simp [update_of_ne hok, ho₁]⟩, by simp; omega⟩
      simp only [update_self, hk₁, ho₁, this, iterate_succ_apply']
      exact hrep _ _ _ hr₁)
    ⟨hk.le, by simpa [hk] using h0, hz, ho⟩ hk.le
  refine key.mono (by nlinarith) fun σ' ⟨⟨hle, hr, hz', ho'⟩, hc⟩ => ?_
  have h0' : σ' k = 0 := by simpa [Cond.eval, hz'] using hc
  exact ⟨by simpa [h0'] using hr, h0', hz', ho'⟩

/-- **Counting-loop rule, uniform body.** `forLoopI` for a body that implements `F` on every
abstract state. -/
theorem forLoop {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb n : ℕ) {a : α}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ a σ, rep a σ → σ z = 0 → σ o = 1 → 0 < σ k →
      WP body σ Tb fun σ' => rep (F a) σ' ∧ σ' k = σ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hk : σ k = n) (hz : σ z = 0) (ho : σ o = 1) :
    WP (BinReg.forLoop z o k body) σ ((n + 1) * (Tb + 2))
      fun σ' => rep (F^[n] a) σ' ∧ σ' k = 0 ∧ σ' z = 0 ∧ σ' o = 1 :=
  forLoopI hzk hok rep F Tb n hrep (fun _ _ σ => hbody _ σ) h0 hk hz ho

/-- **Counting-loop rule, with a bound and a consequence.** `forLoop` with the iteration count
bounded by `N` in the budget and a weakening of the postcondition. -/
theorem forLoop' {α : Type*} {z o k : Fin R} (hzk : z ≠ k) (hok : o ≠ k)
    (rep : α → Regs R → Prop) (F : α → α) (Tb N : ℕ) {a : α} {Q : Regs R → Prop}
    (hrep : ∀ a σ v, rep a σ → rep a (update σ k v))
    (hbody : ∀ i < σ k, ∀ τ, rep (F^[i] a) τ → τ z = 0 → τ o = 1 → 0 < τ k →
      WP body τ Tb fun σ' => rep (F (F^[i] a)) σ' ∧ σ' k = τ k ∧ σ' z = 0 ∧ σ' o = 1)
    (h0 : rep a σ) (hz : σ z = 0) (ho : σ o = 1) (hN : σ k ≤ N)
    (hQ : ∀ σ', rep (F^[σ k] a) σ' → σ' z = 0 → σ' o = 1 → Q σ') :
    WP (BinReg.forLoop z o k body) σ ((N + 1) * (Tb + 2)) Q :=
  (forLoopI hzk hok rep F Tb (σ k) hrep hbody h0 rfl hz ho).mono
    (Nat.mul_le_mul_right _ (by omega)) fun σ' h => hQ σ' h.1 h.2.2.1 h.2.2.2

end WP

end Cslib.Complexity.BinReg
