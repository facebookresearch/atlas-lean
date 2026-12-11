/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Arith
public import CSLibExt.Computability.Complexity.USTCON.Program.RotationMachine

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A term computing the rotation map of Reingold's family

`rotT d hT b` is a term (`Tm 3`) with arguments `![t, V, L]` (a level, the number of a vertex of
the `t`-th graph of `reingoldFamily` and the number of a label) computing the rotation map of the
`t`-th graph on numbers. It runs the stack machine `rotStep` of `RotationMachine` for `2^(t + 2)`
rounds of a loop with five accumulators; `hT` is a term for the rotation map of `H` on numbers
(`hTable H`) and `b` a pair of terms for the base rotation.

## Main results

* `eval_hTable`: `hTable H` computes the rotation map of `H` on numbers.
* `eval_rotT`: `rotT` computes the rotation map of `reingoldFamily G₀ H (labelEquiv d) t` through
  `vtxNum` and `labNum`, if `b` computes that of `G₀`.
* `bounded_rotT`: all values computed by `rotT` stay below any
  `B ≥ (N + 1) (2 d⁵)^(t + 1)`, if those of `b` do.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

variable {d N B : ℕ} {x : List Bool}

/-! ### Arithmetic helpers -/

/-- **Products of terms.** The product of the values of `a` and `b`. -/
@[irreducible] def mulTm {n : ℕ} (a b : Tm n) : Tm n := Tm.app Tm.mulT ![a, b]

/-- **Quotients of terms.** The quotient `⌊a / b⌋` of the values of `a` and `b`. -/
@[irreducible] def divTm {n : ℕ} (a b : Tm n) : Tm n := Tm.app Tm.divT ![a, b]

/-- **Remainders of terms.** The remainder `a mod b` of the values of `a` and `b`. -/
@[irreducible] def modTm {n : ℕ} (a b : Tm n) : Tm n := Tm.app Tm.modT ![a, b]

theorem eval_app1 {n : ℕ} (t : Tm 1) (a : Tm n) (env : Fin n → ℕ) :
    Tm.eval (Tm.app t ![a]) x env = Tm.eval t x ![Tm.eval a x env] := by
  rw [Tm.eval_app]
  congr 1
  funext j
  fin_cases j
  rfl

theorem eval_app2 {n : ℕ} (t : Tm 2) (a c : Tm n) (env : Fin n → ℕ) :
    Tm.eval (Tm.app t ![a, c]) x env = Tm.eval t x ![Tm.eval a x env, Tm.eval c x env] := by
  rw [Tm.eval_app]
  congr 1
  funext j
  fin_cases j <;> rfl

@[simp] theorem eval_mulTm {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    Tm.eval (mulTm a b) x env = Tm.eval a x env * Tm.eval b x env := by
  simp [mulTm]

@[simp] theorem eval_divTm {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    Tm.eval (divTm a b) x env = Tm.eval a x env / Tm.eval b x env := by
  simp [divTm]

@[simp] theorem eval_modTm {n : ℕ} (a b : Tm n) (env : Fin n → ℕ) :
    Tm.eval (modTm a b) x env = Tm.eval a x env % Tm.eval b x env := by
  simp [modTm]

theorem bounded_app1 {n : ℕ} {t : Tm 1} {a : Tm n} {env : Fin n → ℕ}
    (ha : Tm.Bounded B x a env) (ht : Tm.Bounded B x t ![Tm.eval a x env]) :
    Tm.Bounded B x (Tm.app t ![a]) env := by
  have e : (fun j => Tm.eval (![a] j) x env) = ![Tm.eval a x env] := by
    funext j; fin_cases j; rfl
  rw [Tm.bounded_app, e]
  refine ⟨Nat.zero_lt_of_lt (Tm.eval_lt ha), fun j => ?_, ht⟩
  fin_cases j
  exact ha

theorem bounded_app2 {n : ℕ} {t : Tm 2} {a c : Tm n} {env : Fin n → ℕ}
    (ha : Tm.Bounded B x a env) (hc : Tm.Bounded B x c env)
    (ht : Tm.Bounded B x t ![Tm.eval a x env, Tm.eval c x env]) :
    Tm.Bounded B x (Tm.app t ![a, c]) env := by
  have e : (fun j => Tm.eval (![a, c] j) x env) = ![Tm.eval a x env, Tm.eval c x env] := by
    funext j; fin_cases j <;> rfl
  rw [Tm.bounded_app, e]
  refine ⟨Nat.zero_lt_of_lt (Tm.eval_lt ha), fun j => ?_, ht⟩
  fin_cases j
  · exact ha
  · exact hc

theorem bounded_mulTm {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Tm.Bounded B x a env)
    (hb : Tm.Bounded B x b env) (h : Tm.eval a x env * Tm.eval b x env < B) :
    Tm.Bounded B x (mulTm a b) env := by
  unfold mulTm
  exact bounded_app2 ha hb (Tm.bounded_mulT (by simpa using Tm.eval_lt ha)
    (by simpa using Tm.eval_lt hb) (by simpa using h))

theorem bounded_divTm {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Tm.Bounded B x a env)
    (hb : Tm.Bounded B x b env) (h1 : 1 < B) : Tm.Bounded B x (divTm a b) env := by
  unfold divTm
  exact bounded_app2 ha hb (Tm.bounded_divT h1 (by simpa using Tm.eval_lt ha)
    (by simpa using Tm.eval_lt hb))

theorem bounded_modTm {n : ℕ} {a b : Tm n} {env : Fin n → ℕ} (ha : Tm.Bounded B x a env)
    (hb : Tm.Bounded B x b env) (h1 : 1 < B) : Tm.Bounded B x (modTm a b) env := by
  unfold modTm
  exact bounded_app2 ha hb (Tm.bounded_modT h1 (by simpa using Tm.eval_lt ha)
    (by simpa using Tm.eval_lt hb))

/-! ### The table of `H` -/

/-- **The rotation map of `H` on numbers.** `k d + i ↦ k' d + i'` for `(k', i') = H.rot (k, i)`, and
`0` on numbers that are not of this form. -/
def hFun (H : RotationMap (Fin (d ^ 4)) (Fin d)) (r : ℕ) : ℕ :=
  if h : r / d < d ^ 4 ∧ r % d < d then
    (H.rot (⟨r / d, h.1⟩, ⟨r % d, h.2⟩)).1.val * d + (H.rot (⟨r / d, h.1⟩, ⟨r % d, h.2⟩)).2.val
  else 0

theorem hFun_lt (hd : 0 < d) (H : RotationMap (Fin (d ^ 4)) (Fin d)) (r : ℕ) :
    hFun H r < d ^ 4 * d := by
  unfold hFun
  split_ifs with h
  · exact mul_add_lt_mul (Fin.isLt _) (Fin.isLt _)
  · exact Nat.mul_pos (pow_pos hd 4) hd

/-- **The table of `H`.** The term with value `hFun H r` at `r < d⁵`: the rotation map of `H` on
the numbers `k d + i` of pairs `(k, i) ∈ Fin (d⁴) × Fin d`. -/
def hTable (H : RotationMap (Fin (d ^ 4)) (Fin d)) : Tm 1 := Tm.table (hFun H) (d ^ 4 * d)

theorem eval_hTable (H : RotationMap (Fin (d ^ 4)) (Fin d)) (k : Fin (d ^ 4)) (i : Fin d) :
    Tm.eval (hTable H) x ![k.val * d + i.val] =
      (H.rot (k, i)).1.val * d + (H.rot (k, i)).2.val := by
  simp [hTable, hFun, mul_add_val_div, Nat.mod_eq_of_lt i.isLt, mul_add_lt_mul k.isLt i.isLt]

theorem eval_hTable_lt (hd : 0 < d) (H : RotationMap (Fin (d ^ 4)) (Fin d)) (r : ℕ) :
    Tm.eval (hTable H) x ![r] < d ^ 4 * d := by
  rcases lt_or_ge r (d ^ 4 * d) with h | h
  · simp [hTable, h, hFun_lt hd H r]
  · simp [hTable, Nat.not_lt.2 h, hd]

theorem bounded_hTable (hd : 0 < d) (H : RotationMap (Fin (d ^ 4)) (Fin d)) {r : ℕ}
    (h1 : 1 < B) (hr : r < B) (hN : d ^ 4 * d ≤ B) : Tm.Bounded B x (hTable H) ![r] :=
  Tm.bounded_table _ h1 (by simpa using hr) hN fun _ => (hFun_lt hd H _).trans_le hN

/-! ### The step of the machine as terms -/

/-- **States as vectors.** The state as the vector `![mode, level, vertex, label, stack]`. -/
def RotState.toVec (s : RotState) : Fin 5 → ℕ := ![s.mode, s.lvl, s.vtx, s.lab, s.stk]

@[simp] theorem RotState.toVec_zero (s : RotState) : s.toVec 0 = s.mode := rfl
@[simp] theorem RotState.toVec_one (s : RotState) : s.toVec 1 = s.lvl := rfl
@[simp] theorem RotState.toVec_two (s : RotState) : s.toVec 2 = s.vtx := rfl
@[simp] theorem RotState.toVec_three (s : RotState) : s.toVec 3 = s.lab := rfl
@[simp] theorem RotState.toVec_four (s : RotState) : s.toVec 4 = s.stk := rfl

/-- **State variables.** The state variable `i` of a step term. -/
def sv (i : Fin 5) : Tm (3 + 5) := Tm.var (Fin.natAdd 3 i)

/-- **The level variable.** The level argument `t` of a step term. -/
def tv : Tm (3 + 5) := Tm.var (Fin.castAdd 5 0)

@[simp] theorem eval_sv (i : Fin 5) (env : Fin 3 → ℕ) (w : Fin 5 → ℕ) :
    Tm.eval (sv i) x (Fin.append env w) = w i := by
  simp only [sv, Tm.eval_var, Fin.append_right]

@[simp] theorem eval_tv (env : Fin 3 → ℕ) (w : Fin 5 → ℕ) :
    Tm.eval tv x (Fin.append env w) = env 0 := by
  simp only [tv, Tm.eval_var, Fin.append_left]

theorem bounded_sv {i : Fin 5} {env : Fin 3 → ℕ} {w : Fin 5 → ℕ} (h : w i < B) :
    Tm.Bounded B x (sv i) (Fin.append env w) := by
  simpa only [sv, Tm.bounded_var, Fin.append_right] using h

theorem bounded_tv {env : Fin 3 → ℕ} {w : Fin 5 → ℕ} (h : env 0 < B) :
    Tm.Bounded B x tv (Fin.append env w) := by
  simpa only [tv, Tm.bounded_var, Fin.append_left] using h

/-- **The base rotation on numbers.** The base rotation of `G₀` on numbers computed by the terms
`b`. -/
def baseFun (b : Fin 2 → Tm 2) (x : List Bool) (V L : ℕ) : ℕ × ℕ :=
  (Tm.eval (b 0) x ![V, L], Tm.eval (b 1) x ![V, L])

/-- **The table on numbers.** The rotation of `H` on numbers computed by the term `hT`. -/
def tabFun (hT : Tm 1) (x : List Bool) (r : ℕ) : ℕ := Tm.eval hT x ![r]

/-- **First step in `H`.** `hT (V mod d⁴ · d + ⌊L / d⌋)`. -/
def h1Tm (d : ℕ) (hT : Tm 1) : Tm (3 + 5) :=
  Tm.app hT ![Tm.add (mulTm (modTm (sv 2) (Tm.const (d ^ 4))) (Tm.const d))
    (divTm (sv 3) (Tm.const d))]

/-- **Top frame.** The top frame `S mod 2 d⁴` of the stack `S`. -/
def frTm (d : ℕ) : Tm (3 + 5) := modTm (sv 4) (Tm.const (2 * d ^ 4))

/-- **Field `(i', j)` of the top frame.** The field `(i', j)` of the top frame, as `j + d i'`. -/
def ijTm (d : ℕ) : Tm (3 + 5) := divTm (divTm (frTm d) (Tm.const 2)) (Tm.const (d ^ 2))

/-- **Field `q` or `r₁` of the top frame.** The field `q` (first phase) or `r₁` (second phase) of
the top frame. -/
def xTm (d : ℕ) : Tm (3 + 5) := modTm (divTm (frTm d) (Tm.const 2)) (Tm.const (d ^ 2))

/-- **Second step in `H`.** `hT ((L d² + r₁) d + j)`. -/
def h2Tm (d : ℕ) (hT : Tm 1) : Tm (3 + 5) :=
  Tm.app hT ![Tm.add (mulTm (Tm.add (mulTm (sv 3) (Tm.const (d ^ 2))) (xTm d)) (Tm.const d))
    (modTm (ijTm d) (Tm.const d))]

/-- **A base call as terms.** `RotState.callBase` as terms. -/
def baseTm (b : Fin 2 → Tm 2) : Fin 5 → Tm (3 + 5) :=
  ![Tm.const 1, Tm.const 0, Tm.app (b 0) ![sv 2, sv 3], Tm.app (b 1) ![sv 2, sv 3], sv 4]

/-- **A recursive call as terms.** `RotState.callRec` as terms. -/
def callTm (d : ℕ) (hT : Tm 1) : Fin 5 → Tm (3 + 5) :=
  ![Tm.const 0, Tm.sub (sv 1) (Tm.const 1), divTm (sv 2) (Tm.const (d ^ 4)),
    divTm (divTm (h1Tm d hT) (Tm.const d)) (Tm.const (d ^ 2)),
    Tm.add (mulTm (sv 4) (Tm.const (2 * d ^ 4)))
      (mulTm (Tm.const 2) (Tm.add (modTm (divTm (h1Tm d hT) (Tm.const d)) (Tm.const (d ^ 2)))
        (mulTm (Tm.const (d ^ 2)) (Tm.add (modTm (sv 3) (Tm.const d))
          (mulTm (Tm.const d) (modTm (h1Tm d hT) (Tm.const d)))))))]

/-- **A return to a first-phase frame as terms.** `RotState.retPush` as terms. -/
def pushTm (d : ℕ) : Fin 5 → Tm (3 + 5) :=
  ![Tm.const 0, sv 1, sv 2, xTm d,
    Tm.add (mulTm (divTm (sv 4) (Tm.const (2 * d ^ 4))) (Tm.const (2 * d ^ 4)))
      (Tm.add (Tm.const 1) (mulTm (Tm.const 2) (Tm.add (sv 3)
        (mulTm (Tm.const (d ^ 2)) (ijTm d)))))]

/-- **A return to a second-phase frame as terms.** `RotState.retPop` as terms. -/
def popTm (d : ℕ) (hT : Tm 1) : Fin 5 → Tm (3 + 5) :=
  ![Tm.const 1, Tm.add (sv 1) (Tm.const 1),
    Tm.add (mulTm (sv 2) (Tm.const (d ^ 4))) (divTm (h2Tm d hT) (Tm.const d)),
    Tm.add (mulTm (modTm (h2Tm d hT) (Tm.const d)) (Tm.const d)) (divTm (ijTm d) (Tm.const d)),
    divTm (sv 4) (Tm.const (2 * d ^ 4))]

/-- **Case distinction of a step.** The case distinction of `rotStep`: `a` in call mode at level
`0`, `b` in call mode above, `c` and `e` in return mode below the level `t` by the phase bit, `o`
otherwise. -/
def selTm (d : ℕ) (a b c e o : Tm (3 + 5)) : Tm (3 + 5) :=
  Tm.ite (sv 0) (Tm.ite (Tm.ltb (sv 1) tv) (Tm.ite (modTm (frTm d) (Tm.const 2)) e c) o)
    (Tm.ite (sv 1) b a)

/-- **One step of the rotation machine as terms.** -/
def rotStepTm (d : ℕ) (hT : Tm 1) (b : Fin 2 → Tm 2) : Fin 5 → Tm (3 + 5) := fun j =>
  selTm d (baseTm b j) (callTm d hT j) (pushTm d j) (popTm d hT j) (sv j)

/-- **The rotation evaluator.** With arguments `![t, V, L]`: `2^(t + 2)` rounds of `rotStepTm`
from the state `(0, t, V, L, 0)`; component `0` is the final vertex, component `1` the final
label. -/
def rotT (d : ℕ) (hT : Tm 1) (b : Fin 2 → Tm 2) : Fin 2 → Tm 3 := fun j =>
  Tm.iter 5 (Tm.app Tm.powT ![Tm.const 2, Tm.add (Tm.var 0) (Tm.const 2)])
    ![Tm.const 0, Tm.var 0, Tm.var 1, Tm.var 2, Tm.const 0] (rotStepTm d hT b)
    (![sv 2, sv 3] j)

/-! ### Values -/

variable {hT : Tm 1} {b : Fin 2 → Tm 2}

theorem eval_selTm (a b' c e o : Tm (3 + 5)) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (selTm d a b' c e o) x (Fin.append env s.toVec) =
      if s.mode = 0 then
        (if s.lvl = 0 then Tm.eval a x (Fin.append env s.toVec)
          else Tm.eval b' x (Fin.append env s.toVec))
      else if s.lvl < env 0 then
        (if s.stk % (2 * d ^ 4) % 2 = 0 then Tm.eval c x (Fin.append env s.toVec)
          else Tm.eval e x (Fin.append env s.toVec))
      else Tm.eval o x (Fin.append env s.toVec) := by
  simp only [selTm, frTm, Tm.eval_ite, Tm.eval_ltb, eval_sv, eval_tv, eval_modTm,
    Tm.eval_const, RotState.toVec_zero, RotState.toVec_one, RotState.toVec_four]
  by_cases h : s.lvl < env 0 <;> simp [h]

theorem eval_baseTm (j : Fin 5) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (baseTm b j) x (Fin.append env s.toVec) = (s.callBase (baseFun b x)).toVec j := by
  fin_cases j <;> simp [baseTm, RotState.callBase, RotState.toVec, baseFun, eval_app2, -Tm.eval_app]

theorem eval_callTm (j : Fin 5) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (callTm d hT j) x (Fin.append env s.toVec) = (s.callRec d (tabFun hT x)).toVec j := by
  fin_cases j <;>
    simp [callTm, RotState.callRec, RotState.toVec, h1Tm, tabFun, eval_app1, -Tm.eval_app]

theorem eval_pushTm (j : Fin 5) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (pushTm d j) x (Fin.append env s.toVec) = (s.retPush d).toVec j := by
  fin_cases j <;> simp [pushTm, RotState.retPush, RotState.toVec, ijTm, xTm, frTm]

theorem eval_popTm (j : Fin 5) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (popTm d hT j) x (Fin.append env s.toVec) = (s.retPop d (tabFun hT x)).toVec j := by
  fin_cases j <;> simp [popTm, RotState.retPop, RotState.toVec, h2Tm, ijTm, xTm, frTm, tabFun,
    eval_app1, -Tm.eval_app]

/-- **The step terms compute `rotStep`.** -/
theorem eval_rotStepTm (j : Fin 5) (env : Fin 3 → ℕ) (s : RotState) :
    Tm.eval (rotStepTm d hT b j) x (Fin.append env s.toVec) =
      (rotStep d (env 0) (baseFun b x) (tabFun hT x) s).toVec j := by
  simp only [rotStepTm, eval_selTm, rotStep]
  split_ifs
  · exact eval_baseTm j env s
  · exact eval_callTm j env s
  · exact eval_pushTm j env s
  · exact eval_popTm j env s
  · exact eval_sv j env s.toVec

/-- **Initial state.** The state `(0, t, V, L, 0)` that `rotT` starts from with the arguments
`![t, V, L]`. -/
def rotInit (t V L : ℕ) : RotState := ⟨0, t, V, L, 0⟩

/-- **The loop of `rotT` runs the machine.** After `n` rounds the accumulators are the state of
`rotStep` after `n` steps from `rotInit`. -/
theorem orbit_rotT (env : Fin 3 → ℕ) (n : ℕ) :
    Tm.orbit ![Tm.const 0, Tm.var 0, Tm.var 1, Tm.var 2, Tm.const 0] (rotStepTm d hT b) x env n =
      ((rotStep d (env 0) (baseFun b x) (tabFun hT x))^[n]
        (rotInit (env 0) (env 1) (env 2))).toVec := by
  induction n with
  | zero =>
    funext j
    fin_cases j <;> simp [Tm.orbit_zero, rotInit, RotState.toVec]
  | succ n ih =>
    rw [Tm.orbit_succ, ih, Function.iterate_succ_apply']
    funext j
    exact eval_rotStepTm j env _

/-- **The run of the machine in `rotT`.** -/
theorem iterate_rotInit (hd : 0 < d)
    (hbf : ∀ V < N, ∀ L < d * d, (baseFun b x V L).1 < N ∧ (baseFun b x V L).2 < d * d)
    (hhf : ∀ r, tabFun hT x r < d ^ 4 * d) {t V L : ℕ} (hV : V < N * (d ^ 4) ^ t)
    (hL : L < d * d) :
    (rotStep d t (baseFun b x) (tabFun hT x))^[2 ^ (t + 2)] (rotInit t V L) =
      ⟨1, t, (rotN d (baseFun b x) (tabFun hT x) t V L).1,
        (rotN d (baseFun b x) (tabFun hT x) t V L).2, 0⟩ := by
  rw [← rotSteps_add_three, Nat.add_comm, Function.iterate_add_apply]
  have h := rotStep_iterate_call (top := t) hd hbf hhf t le_rfl V L 0 hV hL
  change (rotStep d t (baseFun b x) (tabFun hT x))^[3]
    ((rotStep d t (baseFun b x) (tabFun hT x))^[rotSteps t] ⟨0, t, V, L, 0⟩) = _
  rw [h]
  exact Function.iterate_fixed rotStep_top 3

/-- **The values of `rotT` for any `hT` and `b`.** They are the values of `rotN` for the rotations
`tabFun hT x` and `baseFun b x` on numbers, if these stay in range. -/
theorem eval_rotT_of (hd : 0 < d)
    (hbf : ∀ V < N, ∀ L < d * d, (baseFun b x V L).1 < N ∧ (baseFun b x V L).2 < d * d)
    (hhf : ∀ r, tabFun hT x r < d ^ 4 * d) {t V L : ℕ} (hV : V < N * (d ^ 4) ^ t)
    (hL : L < d * d) :
    Tm.eval (rotT d hT b 0) x ![t, V, L] = (rotN d (baseFun b x) (tabFun hT x) t V L).1 ∧
      Tm.eval (rotT d hT b 1) x ![t, V, L] = (rotN d (baseFun b x) (tabFun hT x) t V L).2 := by
  have hk : Tm.eval (Tm.app Tm.powT ![Tm.const 2, Tm.add (Tm.var 0) (Tm.const 2)]) x
      ![t, V, L] = 2 ^ (t + 2) := by
    simp
  have ho : Tm.orbit ![Tm.const 0, Tm.var 0, Tm.var 1, Tm.var 2, Tm.const 0] (rotStepTm d hT b) x
      ![t, V, L] (2 ^ (t + 2)) = (⟨1, t, (rotN d (baseFun b x) (tabFun hT x) t V L).1,
        (rotN d (baseFun b x) (tabFun hT x) t V L).2, 0⟩ : RotState).toVec := by
    rw [orbit_rotT]
    exact congrArg RotState.toVec (iterate_rotInit hd hbf hhf hV hL)
  simp only [rotT, Tm.eval_iter, hk, ho]
  exact ⟨by simp, by simp⟩

theorem baseFun_lt (hd0 : 0 < d) {G₀ : RotationMap (Fin N) (Fin d × Fin d)}
    (hb : ∀ (v : Fin N) (l : Fin d × Fin d),
      Tm.eval (b 0) x ![v.val, labNum d l] = (G₀.rot (v, l)).1.val ∧
        Tm.eval (b 1) x ![v.val, labNum d l] = labNum d (G₀.rot (v, l)).2) :
    ∀ V < N, ∀ L < d * d, (baseFun b x V L).1 < N ∧ (baseFun b x V L).2 < d * d := by
  intro V hV L hL
  have h := hb ⟨V, hV⟩ (labOfNum hd0 L)
  rw [labNum_labOfNum hd0 hL] at h
  simp only [baseFun, h.1, h.2]
  exact ⟨Fin.isLt _, labNum_lt _⟩

/-- **The rotation evaluator computes Reingold's family.** If the terms `b` compute the rotation
map of `G₀` on numbers, then `rotT d (hTable H) b` computes the rotation map of
`reingoldFamily G₀ H (labelEquiv d) t` on `vtxNum` and `labNum`. -/
theorem eval_rotT (hd : 2 ≤ d) {G₀ : RotationMap (Fin N) (Fin d × Fin d)}
    (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (hb : ∀ (v : Fin N) (l : Fin d × Fin d),
      Tm.eval (b 0) x ![v.val, labNum d l] = (G₀.rot (v, l)).1.val ∧
        Tm.eval (b 1) x ![v.val, labNum d l] = labNum d (G₀.rot (v, l)).2)
    (t : ℕ) (v : ReingoldVertex (Fin N) (Fin (d ^ 4)) t) (l : Fin d × Fin d) :
    Tm.eval (rotT d (hTable H) b 0) x ![t, vtxNum t v, labNum d l] =
        vtxNum t ((reingoldFamily G₀ H (labelEquiv d) t).rot (v, l)).1 ∧
      Tm.eval (rotT d (hTable H) b 1) x ![t, vtxNum t v, labNum d l] =
        labNum d ((reingoldFamily G₀ H (labelEquiv d) t).rot (v, l)).2 := by
  have hd0 : 0 < d := by omega
  have hbf := baseFun_lt hd0 hb
  have hspec := rotN_spec (bf := baseFun b x) (hf := tabFun (hTable H) x) (G₀ := G₀) (H := H)
    (fun v l => by simp only [baseFun, (hb v l).1, (hb v l).2])
    (fun k i => eval_hTable H k i) t v l
  obtain ⟨h0, h1⟩ := eval_rotT_of (N := N) hd0 hbf (eval_hTable_lt hd0 H) (vtxNum_lt t v)
    (labNum_lt l)
  rw [h0, h1, hspec]
  exact ⟨rfl, rfl⟩

/-! ### Bounds -/

theorem consts_lt (hd : 2 ≤ d) (hB : 2 * (d ^ 4 * d) ≤ B) :
    1 < B ∧ 2 < B ∧ d < B ∧ d ^ 2 < B ∧ d * d < B ∧ d ^ 4 < B ∧ 2 * d ^ 4 < B ∧
      d ^ 4 * d < B := by
  have a1 : d ^ 2 = d * d := sq d
  have a2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have a3 : d ^ 4 = d ^ 2 * d ^ 2 := by ring
  have a4 : 2 * d ^ 2 ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul_right (d ^ 2) (by omega)
  have a5 : d ^ 4 * 2 ≤ d ^ 4 * d := Nat.mul_le_mul_left (d ^ 4) hd
  omega

theorem frame_facts (hd0 : 0 < d) (h L : ℕ) :
    L % d + d * (h % d) < d ^ 2 ∧ h / d % d ^ 2 + d ^ 2 * (L % d + d * (h % d)) < d ^ 4 :=
  have hij := add_mul_lt_sq (Nat.mod_lt L hd0) (Nat.mod_lt h hd0)
  ⟨hij, add_mul_lt_pow_four (Nat.mod_lt _ (pow_pos hd0 2)) hij⟩

theorem frame_ij_lt (hd0 : 0 < d) (S : ℕ) : S % (2 * d ^ 4) / 2 / d ^ 2 < d ^ 2 := by
  have hF : 0 < 2 * d ^ 4 := by have := pow_pos hd0 4; omega
  have h1 : S % (2 * d ^ 4) / 2 < d ^ 4 := by have := Nat.mod_lt S hF; omega
  exact (Nat.div_lt_iff_lt_mul (pow_pos hd0 2)).2 (h1.trans_eq (by ring))

theorem stack_push_lt {S X k : ℕ} (hS : S < (2 * d ^ 4) ^ k) (hX : X < d ^ 4) :
    S * (2 * d ^ 4) + 2 * X < (2 * d ^ 4) ^ (k + 1) := by
  rw [pow_succ (2 * d ^ 4) k]
  exact mul_add_lt_mul hS (by omega)

theorem stack_repush_lt {S Y k : ℕ} (hd0 : 0 < d) (hS : S < (2 * d ^ 4) ^ k) (hk : 0 < k)
    (hY : Y < d ^ 4) : S / (2 * d ^ 4) * (2 * d ^ 4) + (1 + 2 * Y) < (2 * d ^ 4) ^ k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hF : 0 < 2 * d ^ 4 := by have := pow_pos hd0 4; omega
  rw [pow_succ (2 * d ^ 4) k] at hS ⊢
  exact mul_add_lt_mul ((Nat.div_lt_iff_lt_mul hF).2 hS) (by omega)

/-- Splits a `Bounded` goal for the step terms into value goals. -/
local macro "rot_bounded" ht:ident hb:ident : tactic =>
  `(tactic| repeat' (first
  | apply $ht
  | apply $hb
  | apply bounded_mulTm
  | apply bounded_divTm
  | apply bounded_modTm
  | apply bounded_app1
  | apply bounded_app2
  | apply bounded_sv
  | apply bounded_tv
  | apply (Tm.bounded_const _ _).2
  | refine (Tm.bounded_add _ _ _).2 ⟨?_, ?_, ?_⟩
  | refine (Tm.bounded_sub _ _ _).2 ⟨?_, ?_⟩))

/-- Computes the values in a value goal of the step terms and closes it by `omega`. -/
local macro "rot_values" : tactic => `(tactic| ((try simp only [eval_mulTm, eval_divTm,
  eval_modTm, eval_app1, eval_app2, eval_sv, eval_tv, Tm.eval_add, Tm.eval_sub, Tm.eval_const,
  RotState.toVec_zero, RotState.toVec_one, RotState.toVec_two, RotState.toVec_three,
  RotState.toVec_four, h1Tm, h2Tm, frTm, ijTm, xTm]); omega))

theorem bounded_selTm {a b' c e o : Tm (3 + 5)} {env : Fin 3 → ℕ} {s : RotState}
    (h1 : 1 < B) (h2 : 2 < B) (hF : 2 * d ^ 4 < B) (hm : s.mode < B) (hl : s.lvl < B)
    (ht : env 0 < B)
    (hS : s.stk < B)
    (ha : s.mode = 0 → s.lvl = 0 → Tm.Bounded B x a (Fin.append env s.toVec))
    (hb : s.mode = 0 → s.lvl ≠ 0 → Tm.Bounded B x b' (Fin.append env s.toVec))
    (hc : s.mode ≠ 0 → s.lvl < env 0 → s.stk % (2 * d ^ 4) % 2 = 0 →
      Tm.Bounded B x c (Fin.append env s.toVec))
    (he : s.mode ≠ 0 → s.lvl < env 0 → s.stk % (2 * d ^ 4) % 2 ≠ 0 →
      Tm.Bounded B x e (Fin.append env s.toVec))
    (ho : s.mode ≠ 0 → ¬ s.lvl < env 0 → Tm.Bounded B x o (Fin.append env s.toVec)) :
    Tm.Bounded B x (selTm d a b' c e o) (Fin.append env s.toVec) := by
  have hpar : Tm.Bounded B x (modTm (frTm d) (Tm.const 2)) (Fin.append env s.toVec) :=
    bounded_modTm (bounded_modTm (bounded_sv hS) ((Tm.bounded_const _ _).2 hF) h1)
      ((Tm.bounded_const _ _).2 h2) h1
  have ev : Tm.eval (modTm (frTm d) (Tm.const 2)) x (Fin.append env s.toVec) =
      s.stk % (2 * d ^ 4) % 2 := by
    simp [frTm]
  simp only [selTm, Tm.bounded_ite, Tm.eval_ltb, eval_sv, eval_tv, RotState.toVec_zero,
    RotState.toVec_one, ev]
  refine ⟨bounded_sv hm, ?_⟩
  by_cases h0 : s.mode = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨bounded_sv hl, ?_⟩
    by_cases hl0 : s.lvl = 0
    · simp only [hl0, ↓reduceIte]; exact ha h0 hl0
    · simp only [hl0, ↓reduceIte]; exact hb h0 hl0
  · simp only [h0, ↓reduceIte]
    refine ⟨(Tm.bounded_ltb _ _ _).2 ⟨bounded_sv hl, bounded_tv ht, h1⟩, ?_⟩
    by_cases hlt : s.lvl < env 0
    · simp only [hlt, Nat.one_ne_zero, ↓reduceIte]
      refine ⟨hpar, ?_⟩
      by_cases hp : s.stk % (2 * d ^ 4) % 2 = 0
      · simp only [hp, ↓reduceIte]; exact hc h0 hlt hp
      · simp only [hp, ↓reduceIte]; exact he h0 hlt hp
    · simp only [hlt, ↓reduceIte]; exact ho h0 hlt

/-- **Every step of the machine stays below the bound.** In a state satisfying `RotInv` with top
level `top`, every value computed by the step terms is below `B`, if `B ≥ 2 d⁵`,
`B ≥ N (d⁴)^top`, `B ≥ (2 d⁴)^top`, `B > top` and the terms `hT` and `b` stay below `B`. -/
theorem bounded_rotStepTm (hd : 2 ≤ d) {top : ℕ} (hB1 : 2 * (d ^ 4 * d) ≤ B)
    (hBN : N * (d ^ 4) ^ top ≤ B) (hBS : (2 * d ^ 4) ^ top ≤ B) (htop : top < B)
    (hTB : ∀ r < d ^ 4 * d, Tm.Bounded B x hT ![r]) (hTv : ∀ r, Tm.eval hT x ![r] < d ^ 4 * d)
    (hbB : ∀ V < N, ∀ L < d * d, ∀ j, Tm.Bounded B x (b j) ![V, L])
    {env : Fin 3 → ℕ} (he : env 0 = top) {s : RotState} (hs : RotInv d N top s) (j : Fin 5) :
    Tm.Bounded B x (rotStepTm d hT b j) (Fin.append env s.toVec) := by
  have hd0 : 0 < d := by omega
  obtain ⟨c1, c2, cd, cd2, cdd, cd4, cF, cd5⟩ := consts_lt hd hB1
  obtain ⟨m, l, V, L, S⟩ := s
  obtain ⟨hm, hl, hV, hL, hS⟩ := hs
  dsimp only at hm hl hV hL hS
  have hF0 : 0 < 2 * d ^ 4 := by have := pow_pos hd0 4; omega
  have fV : V < B := lt_of_lt_of_le hV
    ((Nat.mul_le_mul_left N (Nat.pow_le_pow_right (pow_pos hd0 4) hl)).trans hBN)
  have fS : S < B := lt_of_lt_of_le hS ((Nat.pow_le_pow_right hF0 (Nat.sub_le top l)).trans hBS)
  have fL : L < B := by omega
  have fl : l < B := by omega
  have fm : m < B := by omega
  apply bounded_selTm c1 c2 cF fm fl (by rw [he]; exact htop) fS
  · intro h0 hl0
    dsimp only at h0 hl0
    subst h0 hl0
    rw [pow_zero, mul_one] at hV
    fin_cases j <;> rot_bounded hTB hbB <;> rot_values
  · intro h0 hl0
    dsimp only at h0 hl0
    obtain ⟨fij, fX⟩ := frame_facts hd0 (Tm.eval hT x ![V % d ^ 4 * d + L / d]) L
    have fr1 : V % d ^ 4 * d + L / d < d ^ 4 * d :=
      mul_add_lt_mul (Nat.mod_lt _ (pow_pos hd0 4)) (Nat.div_lt_of_lt_mul hL)
    have fVd : V % d ^ 4 * d < d ^ 4 * d := lt_of_le_of_lt (Nat.le_add_right _ _) fr1
    have fSF := lt_of_lt_of_le (stack_push_lt hS fX)
      ((Nat.pow_le_pow_right hF0 (show top - l + 1 ≤ top by omega)).trans hBS)
    have fSF' := lt_of_le_of_lt (Nat.le_add_right _ _) fSF
    have fw := lt_of_le_of_lt (Nat.le_add_left _ _) fX
    have fu := lt_of_le_of_lt (Nat.le_add_left _ _) fij
    fin_cases j <;> rot_bounded hTB hbB <;> rot_values
  · intro h0 hlt hp
    dsimp only at h0 hlt hp
    rw [he] at hlt
    have fij2 := frame_ij_lt hd0 S
    have fY := add_mul_lt_pow_four (hL.trans_eq (sq d).symm) fij2
    have fSP := lt_of_lt_of_le (stack_repush_lt hd0 hS (by omega) fY)
      ((Nat.pow_le_pow_right hF0 (Nat.sub_le top l)).trans hBS)
    fin_cases j <;> rot_bounded hTB hbB <;> rot_values
  · intro h0 hlt hp
    dsimp only at h0 hlt hp
    rw [he] at hlt
    have fij2 := frame_ij_lt hd0 S
    have fLx : L * d ^ 2 + S % (2 * d ^ 4) / 2 % d ^ 2 < d ^ 4 :=
      (mul_add_lt_mul (hL.trans_eq (sq d).symm) (Nat.mod_lt _ (pow_pos hd0 2))).trans_eq
        (by ring)
    have fr2 := mul_add_lt_mul fLx (Nat.mod_lt (S % (2 * d ^ 4) / 2 / d ^ 2) hd0)
    have hh2 := hTv ((L * d ^ 2 + S % (2 * d ^ 4) / 2 % d ^ 2) * d +
      S % (2 * d ^ 4) / 2 / d ^ 2 % d)
    have fVK : V * d ^ 4 + Tm.eval hT x ![(L * d ^ 2 + S % (2 * d ^ 4) / 2 % d ^ 2) * d +
        S % (2 * d ^ 4) / 2 / d ^ 2 % d] / d < B :=
      calc _ < N * (d ^ 4) ^ l * d ^ 4 :=
            mul_add_lt_mul hV ((Nat.div_lt_iff_lt_mul hd0).2 hh2)
        _ = N * (d ^ 4) ^ (l + 1) := by ring
        _ ≤ N * (d ^ 4) ^ top :=
            Nat.mul_le_mul_left N (Nat.pow_le_pow_right (pow_pos hd0 4) (by omega))
        _ ≤ B := hBN
    have flab := mul_add_lt_mul (Nat.mod_lt (Tm.eval hT x ![(L * d ^ 2 +
      S % (2 * d ^ 4) / 2 % d ^ 2) * d + S % (2 * d ^ 4) / 2 / d ^ 2 % d]) hd0)
      (Nat.div_lt_of_lt_mul (fij2.trans_eq (sq d)))
    have fVK' := lt_of_le_of_lt (Nat.le_add_right _ _) fVK
    have fLd2 := lt_of_le_of_lt (Nat.le_add_right _ _) fLx
    have fr2' := lt_of_le_of_lt (Nat.le_add_right _ _) fr2
    have flab' := lt_of_le_of_lt (Nat.le_add_right _ _) flab
    fin_cases j <;> rot_bounded hTB hbB <;> rot_values
  · intro _ _
    fin_cases j
    · exact bounded_sv (show m < B from fm)
    · exact bounded_sv (show l < B from fl)
    · exact bounded_sv (show V < B from fV)
    · exact bounded_sv (show L < B from fL)
    · exact bounded_sv (show S < B from fS)

/-- **Bounds of `rotT` for any `hT` and `b`.** -/
theorem bounded_rotT_of (hd : 2 ≤ d) {t : ℕ} (hB1 : 2 * (d ^ 4 * d) ≤ B)
    (hBN : N * (d ^ 4) ^ t ≤ B) (hBS : (2 * d ^ 4) ^ t ≤ B) (hBt : 2 ^ (t + 2) < B)
    (hTB : ∀ r < d ^ 4 * d, Tm.Bounded B x hT ![r]) (hTv : ∀ r, Tm.eval hT x ![r] < d ^ 4 * d)
    (hbB : ∀ V < N, ∀ L < d * d, ∀ j, Tm.Bounded B x (b j) ![V, L])
    (hbv : ∀ V < N, ∀ L < d * d, (baseFun b x V L).1 < N ∧ (baseFun b x V L).2 < d * d)
    {V L : ℕ} (hV : V < N * (d ^ 4) ^ t) (hL : L < d * d) (j : Fin 2) :
    Tm.Bounded B x (rotT d hT b j) ![t, V, L] := by
  have hd0 : 0 < d := by omega
  obtain ⟨c1, c2, cd, cd2, cdd, cd4, cF, cd5⟩ := consts_lt hd hB1
  have ht2 : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
  have hVB : V < B := lt_of_lt_of_le hV hBN
  have hinv : RotInv d N t (rotInit t V L) := by
    unfold RotInv rotInit
    exact ⟨Nat.zero_le _, le_rfl, hV, hL, by simp⟩
  have hstate : ∀ n, RotInv d N t
      ((rotStep d t (baseFun b x) (tabFun hT x))^[n] (rotInit t V L)) :=
    rotInv_iterate hd0 hbv hTv hinv
  have horb : ∀ n, Tm.orbit ![Tm.const 0, Tm.var 0, Tm.var 1, Tm.var 2, Tm.const 0]
      (rotStepTm d hT b) x ![t, V, L] n =
        ((rotStep d t (baseFun b x) (tabFun hT x))^[n] (rotInit t V L)).toVec :=
    fun n => orbit_rotT _ n
  have hbody : ∀ s, RotInv d N t s →
      Tm.Bounded B x (![sv 2, sv 3] j) (Fin.append ![t, V, L] s.toVec) := by
    intro s hs
    obtain ⟨-, hl, hV', hL', -⟩ := hs
    fin_cases j
    · exact bounded_sv (lt_of_lt_of_le hV'
        ((Nat.mul_le_mul_left N (Nat.pow_le_pow_right (pow_pos hd0 4) hl)).trans hBN))
    · exact bounded_sv (show s.lab < B by omega)
  simp only [rotT, Tm.bounded_iter]
  refine ⟨?_, fun i => ?_, fun n _ i => ?_, ?_⟩
  · refine bounded_app2 ((Tm.bounded_const _ _).2 c2)
      ((Tm.bounded_add _ _ _).2 ⟨(Tm.bounded_var _ _).2 ?_, (Tm.bounded_const _ _).2 c2, ?_⟩)
      (Tm.bounded_powT c1 ?_ ?_ ?_)
    · simp only [Matrix.cons_val_zero]; omega
    · simp only [Tm.eval_var, Tm.eval_const, Matrix.cons_val_zero]; omega
    · simp only [Matrix.cons_val_zero, Tm.eval_const]; omega
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Tm.eval_add,
        Tm.eval_var, Tm.eval_const]; omega
    · simpa using hBt
  · fin_cases i
    · exact (Tm.bounded_const _ _).2 (by omega)
    · exact (Tm.bounded_var _ _).2 (show t < B by omega)
    · exact (Tm.bounded_var _ _).2 (show V < B by omega)
    · exact (Tm.bounded_var _ _).2 (show L < B by omega)
    · exact (Tm.bounded_const _ _).2 (by omega)
  · rw [horb]
    exact bounded_rotStepTm hd hB1 hBN hBS (by omega) hTB hTv hbB rfl (hstate n) i
  · rw [horb]
    exact hbody _ (hstate _)

/-- **The rotation evaluator stays below the bound.** If the terms `b` compute the rotation map
of `G₀` on numbers and stay below `B` on vertices below `N` and labels below `d²`, then every
value computed by `rotT d (hTable H) b` on `![t, vtxNum t v, labNum d l]` is below any
`B ≥ (N + 1) (2 d⁵)^(t + 1)`. -/
theorem bounded_rotT (hd : 2 ≤ d) {G₀ : RotationMap (Fin N) (Fin d × Fin d)}
    (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (hb : ∀ (v : Fin N) (l : Fin d × Fin d),
      Tm.eval (b 0) x ![v.val, labNum d l] = (G₀.rot (v, l)).1.val ∧
        Tm.eval (b 1) x ![v.val, labNum d l] = labNum d (G₀.rot (v, l)).2)
    (hbB : ∀ v < N, ∀ l < d * d, ∀ j, Tm.Bounded B x (b j) ![v, l])
    {t : ℕ} (hB : (N + 1) * (2 * d ^ 5) ^ (t + 1) ≤ B)
    (v : ReingoldVertex (Fin N) (Fin (d ^ 4)) t) (l : Fin d × Fin d) (j : Fin 2) :
    Tm.Bounded B x (rotT d (hTable H) b j) ![t, vtxNum t v, labNum d l] := by
  have hd0 : 0 < d := by omega
  have hbv := baseFun_lt hd0 hb
  have hP0 : 0 < 2 * d ^ 5 := by have := pow_pos hd0 5; omega
  have hPB : (2 * d ^ 5) ^ (t + 1) ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos N)) hB
  have hNPB : N * (2 * d ^ 5) ^ (t + 1) ≤ B :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_succ N)) hB
  have hle : ∀ {a : ℕ}, a ≤ 2 * d ^ 5 → a ^ t ≤ (2 * d ^ 5) ^ (t + 1) := fun h =>
    (Nat.pow_le_pow_left h t).trans (Nat.pow_le_pow_right hP0 (Nat.le_succ t))
  have h45 : d ^ 4 ≤ d ^ 5 := Nat.pow_le_pow_right hd0 (by norm_num)
  have h5 : d ^ 5 = d ^ 4 * d := pow_succ d 4
  have hB1 : 2 * (d ^ 4 * d) ≤ B :=
    calc 2 * (d ^ 4 * d) = (2 * d ^ 5) ^ 1 := by rw [pow_one, h5]
      _ ≤ (2 * d ^ 5) ^ (t + 1) := Nat.pow_le_pow_right hP0 (by omega)
      _ ≤ B := hPB
  obtain ⟨c1, -, -, -, -, -, -, cd5⟩ := consts_lt hd hB1
  have hBN : N * (d ^ 4) ^ t ≤ B :=
    le_trans (Nat.mul_le_mul_left N (hle (by omega))) hNPB
  have hBS : (2 * d ^ 4) ^ t ≤ B := le_trans (hle (by omega)) hPB
  have hBt : 2 ^ (t + 2) < B := by
    have h32 : 32 ≤ d ^ 5 := by simpa using Nat.pow_le_pow_left hd 5
    have h8 : 8 ^ (t + 1) ≤ (2 * d ^ 5) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
    have h2 : 2 ^ (t + 2) < 8 ^ (t + 1) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  exact bounded_rotT_of hd hB1 hBN hBS hBt
    (fun r hr => bounded_hTable hd0 H (by omega) (by omega) (by omega))
    (eval_hTable_lt hd0 H) hbB hbv (vtxNum_lt t v) (labNum_lt l) j

end Cslib.Complexity.USTCON.Program
