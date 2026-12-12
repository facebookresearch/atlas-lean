/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SavitchTheorem.Program
public import CSLibExt.Computability.Complexity.SavitchTheorem.Reach

/-!
# Correctness of the Savitch register program

The effect of the Savitch register program of `Program.lean` under the bounded semantics `Exec`,
for any routines meeting their specifications (`StepSpec`, `AccSpec`, `InitSpec`): each routine
acts only on its output register, provided an invariant `Env` holds on the routines' registers,
every register stays within a bound `L` that dominates the routines' own registers, and the
depth leaves room `d` for the routine.

At level `k`, the procedure `REACH` writes into `F` the answer `reachCode W E k u v` of Savitch's
predicate on the codes `u` and `v` in `U` and `V` (`exec_reach`), with depth budget
`reachDepth W d k`
and `k` blocks of saved locals of total length `k * (6 * W + 3)` on `SV`. The main command leaves
in `F` whether an accepting code is reachable from the initial one (`exec_savMain`).

## Main results

- `Cslib.Complexity.Savitch.exec_reach`: the effect of `REACH`.
- `Cslib.Complexity.Savitch.exec_savMain`: the effect of the main command.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Function Relation Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
open MetaMathlibExt.BitstringEncoding

variable {Q J : Type} [DecidableEq Q]

/-- **Specification of a routine.** The command `c` runs from every state `s` with `pre s` to
`post s`, at every depth `n` and bound `B` with `n + d ≤ B`, provided every register of `s` has
length at most a bound `L` with `LS ≤ L` and `L + δ ≤ B`. -/
def RoutineSpec (bd : SPr → SavCm Q J) (Ret : J → List Bool → List Bool → Prop) (c : SavCm Q J)
    (pre : Regs (SReg ⊕ Q) → Prop) (post : Regs (SReg ⊕ Q) → Regs (SReg ⊕ Q))
    (d LS δ : ℕ) : Prop :=
  ∀ B L n s, pre s → Bd L s → LS ≤ L → L + δ ≤ B → n + d ≤ B → Exec bd Ret B n c s (post s)

/-- **Specification of the edge routine.** Given the invariant `Env` on the routines' registers,
codes of width $W$ in `U` and `V`, and `F` empty, `stepC` pushes `E u v` onto `F` and changes
nothing else. -/
def StepSpec (bd : SPr → SavCm Q J) (Ret : J → List Bool → List Bool → Prop) (stepC : SavCm Q J)
    (W : ℕ) (E : List Bool → List Bool → Bool) (Env : (Q → List Bool) → Prop)
    (d LS δ : ℕ) : Prop :=
  RoutineSpec bd Ret stepC
    (fun s => Env (fun q => s (.inr q)) ∧ (s (.inl .U)).length = W ∧ (s (.inl .V)).length = W ∧
      s (.inl .F) = [])
    (fun s => update s (.inl .F) [E (s (.inl .U)) (s (.inl .V))]) d LS δ

/-- **Specification of the acceptance routine.** Given the invariant `Env`, a code of width $W$
in `M` and `F` empty, `accC` pushes `acc m` onto `F` and changes nothing else. -/
def AccSpec (bd : SPr → SavCm Q J) (Ret : J → List Bool → List Bool → Prop) (accC : SavCm Q J)
    (W : ℕ) (acc : List Bool → Bool) (Env : (Q → List Bool) → Prop) (d LS δ : ℕ) : Prop :=
  RoutineSpec bd Ret accC
    (fun s => Env (fun q => s (.inr q)) ∧ (s (.inl .M)).length = W ∧ s (.inl .F) = [])
    (fun s => update s (.inl .F) [acc (s (.inl .M))]) d LS δ

/-- **Specification of the initial-code routine.** Given the invariant `Env` and `U` empty,
`initC` writes `c0` into `U` and changes nothing else. -/
def InitSpec (bd : SPr → SavCm Q J) (Ret : J → List Bool → List Bool → Prop) (initC : SavCm Q J)
    (c0 : List Bool) (Env : (Q → List Bool) → Prop) (d LS δ : ℕ) : Prop :=
  RoutineSpec bd Ret initC (fun s => Env (fun q => s (.inr q)) ∧ s (.inl .U) = [])
    (fun s => update s (.inl .U) c0) d LS δ

/-- **Depth budget of `REACH`.** `reachDepth W d k = k * (W + 20) + d + 30`. -/
def reachDepth (W d k : ℕ) : ℕ := k * (W + 20) + d + 30

/-- **Specification of `REACH` at level `k`.** From every state at the entry of `REACH` with
codes `u` and `v` of width $W$ in `U` and `V`, level `k` in `K`, empty locals and scratch
registers, the width in `WID`, the invariant `Env`, every register within `L`, room for `k`
blocks of saved locals on `SV`, and depth budget `reachDepth W d k`, the procedure writes
`reachCode W E k u v` into `F` and changes nothing else. -/
def ReachSpec (stepC accC : SavCm Q J) (Ret : J → List Bool → List Bool → Prop) (W : ℕ)
    (E : List Bool → List Bool → Bool) (Env : (Q → List Bool) → Prop) (B L d k : ℕ) : Prop :=
  ∀ (n : ℕ) (s : Regs (SReg ⊕ Q)), Env (fun q => s (.inr q)) →
    (s (.inl .U)).length = W → (s (.inl .V)).length = W → s (.inl .K) = List.replicate k true →
    s (.inl .F) = [] → s (.inl .M) = [] → s (.inl .DM) = [] → s (.inl .Y) = [] →
    s (.inl .EA) = [] → s (.inl .EB) = [] → s (.inl .WID) = List.replicate W true →
    Bd L s → (s (.inl .SV)).length + k * (6 * W + 3) ≤ L → n + reachDepth W d k ≤ B →
    Exec (savBody stepC accC) Ret B n (.proc .REACH) s
      (update s (.inl .F) [reachCode W E k (s (.inl .U)) (s (.inl .V))])

/-- **States of an enumeration.** The state `s0` with `μ` in `M`, `j` units of remaining width in
`DM`, and the flag `f` in `F`. -/
private abbrev enumSt (s0 : Regs (SReg ⊕ Q)) (μ : List Bool) (j : ℕ) (f : Bool) : Regs (SReg ⊕ Q) :=
  update (update (update s0 (.inl .M) μ) (.inl .DM) (List.replicate j true)) (.inl .F) [f]

-- Splits an equation between states of the program into one goal per register.
scoped macro "regs_split" : tactic => `(tactic| (funext r; rcases r with r | r; cases r))

-- Proves that every register of an explicit state is within a bound.
scoped macro "bdg" : tactic =>
  `(tactic| first
    | assumption
    | ((repeat' apply Bd.update) <;>
        first | assumption | exact Bd.mono ‹_› (by omega) | omega | (simp [*] <;> omega)))

section Proofs

variable {stepC accC : SavCm Q J} {Ret : J → List Bool → List Bool → Prop} {B L : ℕ}

/-- **Rewriting the initial state** of a run. -/
theorem exec_cast_start {R P : Type} [DecidableEq R] {bd : P → Cmd R J P} {n : ℕ}
    {c : Cmd R J P} {s t s' : Regs R} (h : Exec bd Ret B n c s s') (e : s = t) :
    Exec bd Ret B n c t s' := e ▸ h

/-- **A branch on a register with a known top bit** runs the branch of that bit. -/
theorem exec_ifh_some {R P : Type} [DecidableEq R] {bd : P → Cmd R J P} {n : ℕ} {r : R}
    {cn cf ct : Cmd R J P} {s s' : Regs R} {b : Bool} (hr : (s r).head? = some b)
    (h : Exec bd Ret B n (pick cn cf ct (some b)) s s') : Exec bd Ret B n (.ifh r cn cf ct) s s' :=
  .ifh (by rw [hr]; exact h)

/-- **A branch on an empty register** runs the branch for the empty register. -/
theorem exec_ifh_none {R P : Type} [DecidableEq R] {bd : P → Cmd R J P} {n : ℕ} {r : R}
    {cn cf ct : Cmd R J P} {s s' : Regs R} (hr : (s r).head? = none)
    (h : Exec bd Ret B n cn s s') : Exec bd Ret B n (.ifh r cn cf ct) s s' :=
  .ifh (by rw [hr]; exact h)

/-- **Effect of `saveLocals`.** Pushes the blocks of `U`, `V` and `M` onto `SV`. -/
private theorem exec_save {n : ℕ} {s : Regs (SReg ⊕ Q)} (hY : s (.inl .Y) = [])
    (hn : n + 7 ≤ B) (hs : Bd L s) (hLB : L ≤ B)
    (hsv : 2 * (s (.inl .M)).length + 2 * (s (.inl .V)).length + 2 * (s (.inl .U)).length + 3 +
      (s (.inl .SV)).length ≤ L) :
    Exec (savBody stepC accC) Ret B n saveLocals s
      (update s (.inl .SV) (delimit (s (.inl .M)) ++ (delimit (s (.inl .V)) ++
        (delimit (s (.inl .U)) ++ s (.inl .SV))))) := by
  have hsB : Bd B s := hs.mono hLB
  refine .seq (exec_cpBlk (by simp) (by simp) (by simp) hY (by omega) hsB (by bdg)) ?_
  refine .seq (exec_cpBlk (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
    (by bdg)) ?_
  refine (exec_cpBlk (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
    (by bdg)).cast ?_
  simp

/-- **Effect of `restoreLocals`.** Pops the saved `M`, `V` and `U` off `SV`. -/
private theorem exec_restore {n : ℕ} {s : Regs (SReg ⊕ Q)} {u v m sv : List Bool}
    (hSV : s (.inl .SV) = delimit m ++ (delimit v ++ (delimit u ++ sv)))
    (hM : s (.inl .M) = []) (hY : s (.inl .Y) = []) (hn : n + 8 ≤ B) (hLB : L + 2 ≤ B)
    (hs : Bd L s) :
    Exec (savBody stepC accC) Ret B n restoreLocals s
      (update (update (update (update s (.inl .U) u) (.inl .V) v) (.inl .M) m) (.inl .SV) sv) := by
  have hsv := hs (.inl .SV)
  rw [hSV] at hsv
  simp only [List.length_append, length_delimit] at hsv
  have hsB : Bd B s := hs.mono (by omega)
  refine .seq (exec_clr _ (by omega) hsB) ?_
  refine .seq (exec_clr _ (by omega) (by bdg)) ?_
  refine .seq (exec_popBlk (L := L) (by simp) (by simp) (by simp) (l := m)
    (rest := delimit v ++ (delimit u ++ sv)) (by simp [hSV]) (by simp [hY]) (by omega) hLB
    (by bdg) (by bdg)) ?_
  refine .seq (exec_popBlk (L := L) (by simp) (by simp) (by simp) (l := v)
    (rest := delimit u ++ sv) (by simp) (by simp [hY]) (by omega) hLB (by bdg) (by bdg)) ?_
  refine (exec_popBlk (L := L) (by simp) (by simp) (by simp) (l := u) (rest := sv) (by simp)
    (by simp [hY]) (by omega) hLB (by bdg) (by bdg)).cast ?_
  (regs_split <;> simp [hM])

variable {W : ℕ} {E : List Bool → List Bool → Bool} {Env : (Q → List Bool) → Prop} {d : ℕ}

/-- **Effect of `callFirst`.** Writes `reachCode W E k u m` into `F`, for `u` in `U` and `m` in
`M`. -/
private theorem exec_callFirst {k n : ℕ} {s : Regs (SReg ⊕ Q)}
    (hR : ReachSpec stepC accC Ret W E Env B L d k) (henv : Env (fun q => s (.inr q)))
    (hU : (s (.inl .U)).length = W) (hV : (s (.inl .V)).length ≤ W)
    (hM : (s (.inl .M)).length = W) (hK : s (.inl .K) = List.replicate k true)
    (hF : s (.inl .F) = []) (hDM : s (.inl .DM) = []) (hY : s (.inl .Y) = [])
    (hEA : s (.inl .EA) = []) (hEB : s (.inl .EB) = [])
    (hWID : s (.inl .WID) = List.replicate W true) (hs : Bd L s)
    (hsv : (s (.inl .SV)).length + (k + 1) * (6 * W + 3) ≤ L) (hLB : L + 2 ≤ B)
    (hn : n + reachDepth W d k + 10 ≤ B) :
    Exec (savBody stepC accC) Ret B n callFirst s
      (update s (.inl .F) [reachCode W E k (s (.inl .U)) (s (.inl .M))]) := by
  have hk : (k + 1) * (6 * W + 3) = k * (6 * W + 3) + (6 * W + 3) := Nat.succ_mul k _
  refine .seq (exec_save hY (by omega) hs (by omega) (by omega)) ?_
  refine .seq (exec_clr _ (by omega) (by bdg)) ?_
  refine .seq (exec_mvo (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
    (by bdg)) ?_
  refine .seq (hR (n + 1) _ (by simpa using henv) (by simp [hU]) (by simp [hM]) (by simp [hK])
    (by simp [hF]) (by simp) (by simp [hDM]) (by simp [hY]) (by simp [hEA]) (by simp [hEB])
    (by simp [hWID]) (by bdg) (by simp; omega) (by omega)) ?_
  refine (exec_restore (u := s (.inl .U)) (v := s (.inl .V)) (m := s (.inl .M))
    (sv := s (.inl .SV)) (by simp) (by simp) (by simp [hY]) (by omega) hLB (by bdg)).cast ?_
  (regs_split <;> simp)

/-- **Effect of `callSecond`.** Writes `reachCode W E k m v` into `F`, for `m` in `M` and `v` in
`V`. -/
private theorem exec_callSecond {k n : ℕ} {s : Regs (SReg ⊕ Q)}
    (hR : ReachSpec stepC accC Ret W E Env B L d k) (henv : Env (fun q => s (.inr q)))
    (hU : (s (.inl .U)).length ≤ W) (hV : (s (.inl .V)).length = W)
    (hM : (s (.inl .M)).length = W) (hK : s (.inl .K) = List.replicate k true)
    (hF : s (.inl .F) = []) (hDM : s (.inl .DM) = []) (hY : s (.inl .Y) = [])
    (hEA : s (.inl .EA) = []) (hEB : s (.inl .EB) = [])
    (hWID : s (.inl .WID) = List.replicate W true) (hs : Bd L s)
    (hsv : (s (.inl .SV)).length + (k + 1) * (6 * W + 3) ≤ L) (hLB : L + 2 ≤ B)
    (hn : n + reachDepth W d k + 10 ≤ B) :
    Exec (savBody stepC accC) Ret B n callSecond s
      (update s (.inl .F) [reachCode W E k (s (.inl .M)) (s (.inl .V))]) := by
  have hk : (k + 1) * (6 * W + 3) = k * (6 * W + 3) + (6 * W + 3) := Nat.succ_mul k _
  refine .seq (exec_save hY (by omega) hs (by omega) (by omega)) ?_
  refine .seq (exec_clr _ (by omega) (by bdg)) ?_
  refine .seq (exec_mvo (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
    (by bdg)) ?_
  refine .seq (hR (n + 1) _ (by simpa using henv) (by simp [hM]) (by simp [hV]) (by simp [hK])
    (by simp [hF]) (by simp) (by simp [hDM]) (by simp [hY]) (by simp [hEA]) (by simp [hEB])
    (by simp [hWID]) (by bdg) (by simp; omega) (by omega)) ?_
  refine (exec_restore (u := s (.inl .U)) (v := s (.inl .V)) (m := s (.inl .M))
    (sv := s (.inl .SV)) (by simp) (by simp) (by simp [hY]) (by omega) hLB (by bdg)).cast ?_
  (regs_split <;> simp)

/-- **Effect of `visitCode c1 c2`.** With the flag `f` in `F`, if `c1` writes `a` and (when `a`
holds) `c2` writes `b` into an emptied `F`, then `visitCode c1 c2` writes `f || (a && b)`. -/
private theorem exec_visitCode {c1 c2 : SavCm Q J} {n : ℕ} {s : Regs (SReg ⊕ Q)} {f a b : Bool}
    (hF : s (.inl .F) = [f]) (hs : Bd B s) (h1B : 1 ≤ B) (hn : n + 4 ≤ B)
    (h1 : f = false → Exec (savBody stepC accC) Ret B (n + 1) c1 (update s (.inl .F) [])
      (update s (.inl .F) [a]))
    (h2 : f = false → a = true → Exec (savBody stepC accC) Ret B n c2 (update s (.inl .F) [])
      (update s (.inl .F) [b])) :
    Exec (savBody stepC accC) Ret B n (visitCode c1 c2) s (update s (.inl .F) [f || (a && b)]) := by
  cases f
  · refine exec_ifh_some (b := false) (by simp [hF]) ?_
    simp only [pick]
    refine .seq (exec_clr _ (by omega) hs) (.seq (h1 rfl) ?_)
    cases a
    · refine exec_ifh_some (b := false) (by simp) ?_
      simp only [pick]
      exact (exec_skip (by omega) (hs.update _ (by simp; omega))).cast (by simp)
    · refine exec_ifh_some (b := true) (by simp) ?_
      simp only [pick]
      refine .seq (exec_clr _ (by omega) (hs.update _ (by simp; omega))) ?_
      exact exec_cast_start ((h2 rfl rfl).cast (by simp)) (by simp)
  · refine exec_ifh_some (b := true) (by simp [hF]) ?_
    simp only [pick]
    exact (exec_skip (by omega) hs).cast (by rw [Bool.true_or, ← hF, update_eq_self])

/-- **Effect of an enumeration.** If visiting the code `μ` (of width $W$) with flag `f` writes
`f || g μ`, then procedure `p` with body `enumBody vc p`, started with `μ` in `M` and `j` units
of width in `DM` (where `μ.length + j = W`), writes `f || anyPrefix g j μ`. -/
private theorem exec_enum {p : SPr} {vc : SavCm Q J} (hp : savBody stepC accC p = enumBody vc p)
    (g : List Bool → Bool) {s0 : Regs (SReg ⊕ Q)} {dv : ℕ} (hs0 : Bd L s0) (hW1 : W + 1 ≤ L)
    (hLB : L ≤ B)
    (hvis : ∀ (n : ℕ) (μ : List Bool) (f : Bool), μ.length = W → n + dv ≤ B →
      Exec (savBody stepC accC) Ret B n vc (enumSt s0 μ 0 f) (enumSt s0 μ 0 (f || g μ))) :
    ∀ (j n : ℕ) (μ : List Bool) (f : Bool), μ.length + j = W → n + j + dv + 3 ≤ B →
      Exec (savBody stepC accC) Ret B n (.proc p) (enumSt s0 μ j f)
        (enumSt s0 μ j (f || anyPrefix g j μ))
  | 0, n, μ, f, hμ, hn => by
    refine .proc ?_
    rw [hp]
    refine exec_ifh_none (by simp [enumSt]) ?_
    exact hvis n μ f (by simpa using hμ) (by omega)
  | j + 1, n, μ, f, hμ, hn => by
    refine .proc ?_
    rw [hp]
    refine exec_ifh_some (b := true) (by simp [enumSt, List.replicate_succ]) ?_
    simp only [pick, branchMid]
    have hsB : Bd B s0 := hs0.mono hLB
    refine .seq (exec_pop _ (by omega) (by bdg)) ?_
    refine .seq (exec_push _ _ (by omega) (by bdg)) ?_
    refine .seq (exec_cast_start (exec_enum hp g hs0 hW1 hLB hvis j (n + 1) (false :: μ) f
      (by simp; omega) (by omega))
      (by regs_split <;> simp [enumSt, List.replicate_succ])) ?_
    refine .seq (exec_pop _ (by omega) (by bdg)) ?_
    refine .seq (exec_push _ _ (by omega) (by bdg)) ?_
    refine .seq (exec_cast_start (exec_enum hp g hs0 hW1 hLB hvis j (n + 1) (true :: μ)
      (f || anyPrefix g j (false :: μ)) (by simp; omega) (by omega))
      (by regs_split <;> simp [enumSt])) ?_
    refine .seq (exec_pop _ (by omega) (by bdg)) ?_
    refine (exec_push _ _ (by omega) (by bdg)).cast ?_
    (regs_split <;> simp [enumSt, anyPrefix, Bool.or_assoc, List.replicate_succ])

variable (stepC accC) in
/-- **Effect of `REACH`.** If the edge routine meets `StepSpec` with register bound `LS` and slack
`δ`, then for every bound `L` with $W + 1 \le L$, `LS ≤ L` and $L + \delta + 3 \le B$, every level
`k` meets `ReachSpec` with these bounds `B` and `L`. -/
theorem exec_reach {LS δ : ℕ}
    (hstep : StepSpec (savBody stepC accC) Ret stepC W E Env d LS δ) (hW1 : W + 1 ≤ L)
    (hLS : LS ≤ L) (hLB : L + δ + 3 ≤ B) :
    ∀ k, ReachSpec stepC accC Ret W E Env B L d k
  | 0 => by
    intro n s henv hU hV hK hF _ _ hY hEA hEB _ hs _ hn
    simp only [reachDepth, Nat.zero_mul, Nat.zero_add] at hn
    refine .proc (exec_ifh_none (by simp [hK]) ?_)
    rw [reachCode_zero hU hV]
    have hsU := hs (.inl .U)
    have hsV := hs (.inl .V)
    refine .seq (exec_cp (by simp) (by simp) (by simp) hY (by omega) (by bdg) (by bdg)) ?_
    refine .seq (exec_cp (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
      (by bdg)) ?_
    refine .seq (exec_eqR (L := L) (by simp) (by simp) (by simp) (by simp [hF]) (by omega)
      (by omega) (by omega) (by bdg)) ?_
    refine exec_ifh_some (b := decide (s (.inl .U) = s (.inl .V))) (by simp [hEA, hEB]) ?_
    by_cases huv : s (.inl .U) = s (.inl .V)
    · rw [decide_eq_true huv]
      simp only [pick]
      exact (exec_skip (by omega) (by bdg)).cast
        (by regs_split <;> simp [hEA, hEB, huv])
    · rw [decide_eq_false huv]
      simp only [pick]
      refine .seq (exec_clr _ (by omega) (by bdg)) ?_
      refine (hstep B L n _ ⟨by simpa using henv, by simp [hU], by simp [hV], by simp⟩ (by bdg)
        hLS (by omega) (by omega)).cast ?_
      (regs_split <;> simp [hEA, hEB])
  | k + 1 => by
    intro n s henv hU hV hK hF hM hDM hY hEA hEB hWID hs hsv hn
    have hR := exec_reach hstep hW1 hLS hLB k
    have hd : reachDepth W d (k + 1) = reachDepth W d k + W + 20 := by
      simp only [reachDepth, Nat.succ_mul]; omega
    rw [hd] at hn
    refine .proc (exec_ifh_some (b := true) (by simp [hK, List.replicate_succ]) ?_)
    simp only [pick, reachRec]
    have hsK : k + 1 ≤ L := by
      have h := hs (.inl .K)
      rw [hK, List.length_replicate] at h
      exact h
    have hval :
        anyPrefix (fun μ => reachCode W E k (s (.inl .U)) μ && reachCode W E k μ (s (.inl .V))) W
          [] =
        reachCode W E (k + 1) (s (.inl .U)) (s (.inl .V)) := by
      apply Bool.eq_iff_iff.mpr
      rw [anyPrefix_iff, reachCode_succ hU hV]
      simp [Bool.and_eq_true]
    have hs0 : Bd L (update s (.inl .K) (List.replicate k true)) :=
      hs.update _ (by simp only [List.length_replicate]; omega)
    refine .seq (exec_pop _ (by omega) (by bdg)) ?_
    refine .seq (exec_push _ _ (by omega) (by bdg)) ?_
    refine .seq (exec_cp (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
      (by bdg)) ?_
    refine .seq (exec_cast_start (exec_enum (p := .ENUM) (vc := visitCode callFirst callSecond) rfl
      (fun μ => reachCode W E k (s (.inl .U)) μ && reachCode W E k μ (s (.inl .V)))
      (s0 := update s (.inl .K) (List.replicate k true)) (dv := reachDepth W d k + 11) hs0 hW1
      (by omega) ?_ W (n + 1) [] false (by simp) (by omega))
      (by regs_split <;>
        simp [enumSt, hK, hF, hM, hDM, hWID, List.replicate_succ])) ?_
    · intro n' μ f hμ hn'
      refine (exec_visitCode (f := f) (a := reachCode W E k (s (.inl .U)) μ)
        (b := reachCode W E k μ (s (.inl .V)))
        (by simp [enumSt]) (by bdg) (by omega) (by omega) (fun _ => ?_) (fun _ _ => ?_)).cast
        (by simp [enumSt])
      · refine (exec_callFirst hR (by simpa using henv) (by simp [enumSt, hU])
          (by simp [enumSt, hV])
          (by simp [enumSt, hμ]) (by simp [enumSt]) (by simp [enumSt]) (by simp [enumSt])
          (by simp [enumSt, hY])
          (by simp [enumSt, hEA]) (by simp [enumSt, hEB]) (by simp [enumSt, hWID]) (by bdg)
          (by simpa [enumSt] using hsv) (by omega) (by omega)).cast ?_
        simp [enumSt]
      · refine (exec_callSecond hR (by simpa using henv) (by simp [enumSt, hU])
          (by simp [enumSt, hV])
          (by simp [enumSt, hμ]) (by simp [enumSt]) (by simp [enumSt]) (by simp [enumSt])
          (by simp [enumSt, hY])
          (by simp [enumSt, hEA]) (by simp [enumSt, hEB]) (by simp [enumSt, hWID]) (by bdg)
          (by simpa [enumSt] using hsv) (by omega) (by omega)).cast ?_
        simp [enumSt]
    refine .seq (exec_clr _ (by omega) (by bdg)) ?_
    refine (exec_push _ _ (by omega) (by bdg)).cast ?_
    (regs_split <;> simp [enumSt, hK, hM, hDM, hval, List.replicate_succ])

variable (stepC accC) in
/-- **Effect of the main command.** For routines meeting their specifications, from a state
with the invariant `Env`, the width $W$ in `WID` and every other register of the program empty,
with every register within a bound `L` that leaves room for $W + 1$ blocks of saved locals, and
with depth budget `reachDepth W d W + W + d + 20`, the main command ends with `F = [b]`, where `b`
holds
iff some accepting code of width $W$ is reachable from the initial code `c0` by edges
`codeEdge W E`. -/
theorem exec_savMain {initC : SavCm Q J} {acc : List Bool → Bool} {c0 : List Bool} {LS δ : ℕ}
    (hstep : StepSpec (savBody stepC accC) Ret stepC W E Env d LS δ)
    (hacc : AccSpec (savBody stepC accC) Ret accC W acc Env d LS δ)
    (hinit : InitSpec (savBody stepC accC) Ret initC c0 Env d LS δ)
    (hc0 : c0.length = W) (hW1 : W + 1 ≤ L) (hLS : LS ≤ L) (hLB : L + δ + 3 ≤ B)
    (hSVL : (W + 1) * (6 * W + 3) ≤ L) (hD : reachDepth W d W + W + d + 20 ≤ B)
    {s : Regs (SReg ⊕ Q)} (henv : Env (fun q => s (.inr q)))
    (hWID : s (.inl .WID) = List.replicate W true) (hU : s (.inl .U) = [])
    (hV : s (.inl .V) = []) (hM : s (.inl .M) = []) (hDM : s (.inl .DM) = [])
    (hK : s (.inl .K) = []) (hF : s (.inl .F) = []) (hSV : s (.inl .SV) = [])
    (hY : s (.inl .Y) = []) (hEA : s (.inl .EA) = []) (hEB : s (.inl .EB) = [])
    (hs : Bd L s) :
    ∃ s' b, Exec (savBody stepC accC) Ret B 0 (savMain initC) s s' ∧ s' (.inl .F) = [b] ∧
      (b = true ↔ ∃ μ : List Bool, μ.length = W ∧ acc μ = true ∧
        ReflTransGen (codeEdge W E) c0 μ) := by
  have hR := exec_reach stepC accC hstep hW1 hLS hLB W
  set g : List Bool → Bool := fun μ => acc μ && reachCode W E W c0 μ with hg
  set s1 := update (update s (.inl .U) c0) (.inl .K) (List.replicate W true) with hs1
  have hs1b : Bd L s1 := (hs.update _ (by omega)).update _ (by simp; omega)
  have hex : Exec (savBody stepC accC) Ret B 0 (savMain initC) s
      (enumSt s1 [] W (false || anyPrefix g W [])) := by
    refine .seq (hinit B L 1 s ⟨henv, hU⟩ hs hLS (by omega) (by omega)) ?_
    refine .seq (exec_cp (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
      (by bdg)) ?_
    refine .seq (exec_push _ _ (by omega) (by bdg)) ?_
    refine .seq (exec_cp (by simp) (by simp) (by simp) (by simp [hY]) (by omega) (by bdg)
      (by bdg)) ?_
    refine exec_cast_start (exec_enum (p := .TOP) (vc := visitCode accC callFirst) rfl g (s0 := s1)
      (dv := reachDepth W d W + d + 11) hs1b hW1 (by omega) ?_ W 0 [] false (by simp) (by omega))
      (by (regs_split <;> simp [enumSt, hs1, hK, hF, hM, hDM, hWID]))
    intro n' μ f hμ hn'
    refine (exec_visitCode (f := f) (a := acc μ) (b := reachCode W E W c0 μ) (by simp [enumSt])
      (by bdg)
      (by omega) (by omega) (fun _ => ?_) (fun _ _ => ?_)).cast (by simp [enumSt, hg])
    · refine (hacc B L (n' + 1) _ ⟨by simpa [hs1] using henv, by simp [enumSt, hμ], by simp⟩
        (by bdg) hLS (by omega) (by omega)).cast ?_
      simp [enumSt]
    · refine (exec_callFirst hR (by simpa [hs1] using henv) (by simp [enumSt, hs1, hc0])
        (by simp [enumSt, hs1, hV]) (by simp [enumSt, hμ]) (by simp [enumSt, hs1])
        (by simp [enumSt])
        (by simp [enumSt]) (by simp [enumSt, hs1, hY]) (by simp [enumSt, hs1, hEA])
        (by simp [enumSt, hs1, hEB])
        (by simp [enumSt, hs1, hWID]) (by bdg) (by simpa [enumSt, hs1, hSV] using hSVL) (by omega)
        (by omega)).cast ?_
      simp [enumSt, hs1]
  refine ⟨_, anyPrefix g W [], hex, by simp [enumSt], ?_⟩
  rw [anyPrefix_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    simp only [List.append_nil, hg, Bool.and_eq_true] at h
    exact ⟨q, hq, h.1, (reachCode_iff_reflTransGen hc0 hq).mp h.2⟩
  · rintro ⟨μ, hμ, ha, hr⟩
    refine ⟨μ, hμ, ?_⟩
    simp only [List.append_nil, hg, Bool.and_eq_true]
    exact ⟨ha, (reachCode_iff_reflTransGen hc0 hμ).mpr hr⟩

end Proofs

end Cslib.Complexity.Savitch
