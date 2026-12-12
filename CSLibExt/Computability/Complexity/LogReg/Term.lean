/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Function.Iterate

import Cslib.Computability.Circuit.Composition

/-!
# Terms over a read-only input

A first-order functional language whose terms denote natural numbers computed from a Boolean
input word `x` and an environment of variables. It is the source language of the compiler to
log-space register programs (`Cslib.Complexity.LogReg.Tm.compile`, in `LogReg.TermCompile`): a
term denotes a function, and the compiled program computes it with one register per variable,
one per accumulator of each loop and a fixed number of scratch registers.

A term `t : Tm n` has `n` free variables (de Bruijn indices `Fin n`). The constructors are
variables, constants, the input length, the input symbol at a position (`LogReg.sym`),
addition, truncated subtraction, halving, the comparison `ltb` (`1` or `0`), a branch on whether
a term is `0`, and the loop `iter m k init step body`: it runs `m` accumulators, started at the
values of `init`, through `k` simultaneous updates by `step`, and then evaluates `body` with the
final accumulators as `m` more variables.

`Bounded B x t env` says that every value computed while evaluating `t` (in the branches that
are taken and the loop rounds that run) is below `B`; the compiled program then runs within the
register bound `B`.

## Main definitions

* `Cslib.Complexity.LogReg.Tm`, `Tm.eval`, `Tm.orbit`, `Tm.Bounded`.
* `Tm.rename`, `Tm.app` (a term with `k` variables applied to `k` argument terms), `Tm.closed`
  (a closed term in a context with `n` variables).
* Derived forms: `Tm.accV` (accumulator variables), `Tm.letT` (local definitions),
  `Tm.isSomeAt` (nonzero test), `Tm.bitT` (an input bit).

## Main results

* `Tm.eval_lt`: the value of a bounded term is below the bound.
* `Tm.eval_rename`, `Tm.bounded_rename`, `Tm.eval_app`, `Tm.bounded_app`, `Tm.eval_closed`,
  `Tm.bounded_closed`.
-/

@[expose] public section

namespace Cslib.Complexity.LogReg

/-- **Terms over a read-only input** with `n` free variables: variables, constants `c`, the
input length, the input symbol at the position given by a term, sums, truncated differences,
halves, the comparison `ltb a b` (`1` if `a < b`, else `0`), the branch `ite c a b` (`b` if `c`
is `0`, else `a`) and the loop `iter m k init step body` with `m` accumulators. -/
inductive Tm : ℕ → Type
  | var {n : ℕ} (i : Fin n) : Tm n
  | const {n : ℕ} (c : ℕ) : Tm n
  | len {n : ℕ} : Tm n
  | read {n : ℕ} (a : Tm n) : Tm n
  | add {n : ℕ} (a b : Tm n) : Tm n
  | sub {n : ℕ} (a b : Tm n) : Tm n
  | half {n : ℕ} (a : Tm n) : Tm n
  | ltb {n : ℕ} (a b : Tm n) : Tm n
  | ite {n : ℕ} (c a b : Tm n) : Tm n
  | iter {n : ℕ} (m : ℕ) (k : Tm n) (init : Fin m → Tm n) (step : Fin m → Tm (n + m))
      (body : Tm (n + m)) : Tm n

namespace Tm

/-- **Value of a term.** On input `x` with the variables given by `env`: `var i` is `env i`,
`const c` is `c`, `len` is `|x|`, `read a` is `sym x a`, `add`, `sub` and `half` are `a + b`,
`a ∸ b` and `⌊a / 2⌋`, `ltb a b` is `1` if `a < b` and `0` otherwise, `ite c a b` is `b` if
`c = 0` and `a` otherwise, and `iter m k init step body` is the value of `body` with the
variables of `env` followed by the accumulators `F^[k] (init)`, where `F acc j` is the value of
`step j` with the variables of `env` followed by `acc`. -/
def eval : {n : ℕ} → Tm n → List Bool → (Fin n → ℕ) → ℕ
  | _, var i, _, env => env i
  | _, const c, _, _ => c
  | _, len, x, _ => x.length
  | _, read a, x, env => sym x (eval a x env)
  | _, add a b, x, env => eval a x env + eval b x env
  | _, sub a b, x, env => eval a x env - eval b x env
  | _, half a, x, env => eval a x env / 2
  | _, ltb a b, x, env => if eval a x env < eval b x env then 1 else 0
  | _, ite c a b, x, env => if eval c x env = 0 then eval b x env else eval a x env
  | _, iter _ k init step body, x, env =>
      eval body x (Fin.append env
        ((fun acc j => eval (step j) x (Fin.append env acc))^[eval k x env]
          (fun j => eval (init j) x env)))

/-- **Accumulators of a loop.** The accumulators of `iter m k init step body` after `s` rounds,
with the variables given by `env`: `F^[s] (init)` for the update `F` of `step`. -/
def orbit {n m : ℕ} (init : Fin m → Tm n) (step : Fin m → Tm (n + m)) (x : List Bool)
    (env : Fin n → ℕ) (s : ℕ) : Fin m → ℕ :=
  (fun acc j => eval (step j) x (Fin.append env acc))^[s] fun j => eval (init j) x env

/-- **Variables by number.** `v i` is the variable `⟨i, h⟩`, the bound `i < n` proved by
`decide`. -/
def v {n : ℕ} (i : ℕ) (h : i < n := by decide) : Tm n := var ⟨i, h⟩

/-- **Entries of appended tuples.** Entry `i` of `Fin.append u w` is `u i` for `i < n` and
`w (i - n)` otherwise. -/
private theorem append_mk {α : Type*} {n m : ℕ} (u : Fin n → α) (w : Fin m → α) (i : ℕ)
    (h : i < n + m) :
    Fin.append u w ⟨i, h⟩ = if hi : i < n then u ⟨i, hi⟩ else w ⟨i - n, by omega⟩ := by
  simp only [Fin.append, Fin.addCases, Fin.castLT, Fin.subNat]
  split
  · rfl
  · simp

@[simp] theorem eval_v {n : ℕ} (i : ℕ) (h : i < n) (x : List Bool) (env : Fin n → ℕ) :
    eval (v i h) x env = env ⟨i, h⟩ := rfl

/-- **Variables of an extended environment.** Variable `i` of `Fin.append env acc` is `env i`
for `i < n` and `acc (i - n)` otherwise. -/
@[simp 1100] theorem eval_v_append {n m : ℕ} (i : ℕ) (h : i < n + m) (x : List Bool)
    (env : Fin n → ℕ) (acc : Fin m → ℕ) :
    eval (v i h) x (Fin.append env acc) =
      if hi : i < n then env ⟨i, hi⟩ else acc ⟨i - n, by omega⟩ := append_mk _ _ _ _

@[simp] theorem eval_var {n : ℕ} (i : Fin n) (x : List Bool) (env : Fin n → ℕ) :
    eval (var i) x env = env i := rfl

@[simp] theorem eval_const {n : ℕ} (c : ℕ) (x : List Bool) (env : Fin n → ℕ) :
    eval (const c) x env = c := rfl

@[simp] theorem eval_len {n : ℕ} (x : List Bool) (env : Fin n → ℕ) :
    eval (len : Tm n) x env = x.length := rfl

@[simp] theorem eval_read {n : ℕ} (a : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (read a) x env = sym x (eval a x env) := rfl

@[simp] theorem eval_add {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (add a b) x env = eval a x env + eval b x env := rfl

@[simp] theorem eval_sub {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (sub a b) x env = eval a x env - eval b x env := rfl

@[simp] theorem eval_half {n : ℕ} (a : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (half a) x env = eval a x env / 2 := rfl

@[simp] theorem eval_ltb {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (ltb a b) x env = if eval a x env < eval b x env then 1 else 0 := rfl

@[simp] theorem eval_ite {n : ℕ} (c a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (ite c a b) x env = if eval c x env = 0 then eval b x env else eval a x env := rfl

@[simp] theorem eval_iter {n m : ℕ} (k : Tm n) (init : Fin m → Tm n)
    (step : Fin m → Tm (n + m)) (body : Tm (n + m)) (x : List Bool) (env : Fin n → ℕ) :
    eval (iter m k init step body) x env =
      eval body x (Fin.append env (orbit init step x env (eval k x env))) := rfl

theorem orbit_zero {n m : ℕ} (init : Fin m → Tm n) (step : Fin m → Tm (n + m)) (x : List Bool)
    (env : Fin n → ℕ) : orbit init step x env 0 = fun j => eval (init j) x env := rfl

theorem orbit_succ {n m : ℕ} (init : Fin m → Tm n) (step : Fin m → Tm (n + m)) (x : List Bool)
    (env : Fin n → ℕ) (s : ℕ) :
    orbit init step x env (s + 1) =
      fun j => eval (step j) x (Fin.append env (orbit init step x env s)) := by
  simp only [orbit, Function.iterate_succ_apply']

/-- **Bounded evaluation.** `Bounded B x t env`: every value computed while evaluating `t` on
input `x` with the variables `env` is below `B`: the values of variables, constants, the input
length, symbols (`2 < B`), sums and comparison results (`1 < B`), in the branch that is taken
and in every round of every loop that runs (the accumulators of round `s` are
`orbit init step x env s`). -/
def Bounded (B : ℕ) (x : List Bool) : {n : ℕ} → Tm n → (Fin n → ℕ) → Prop
  | _, var i, env => env i < B
  | _, const c, _ => c < B
  | _, len, _ => x.length < B
  | _, read a, env => Bounded B x a env ∧ 2 < B
  | _, add a b, env => Bounded B x a env ∧ Bounded B x b env ∧ eval a x env + eval b x env < B
  | _, sub a b, env => Bounded B x a env ∧ Bounded B x b env
  | _, half a, env => Bounded B x a env
  | _, ltb a b, env => Bounded B x a env ∧ Bounded B x b env ∧ 1 < B
  | _, ite c a b, env => Bounded B x c env ∧
      (if eval c x env = 0 then Bounded B x b env else Bounded B x a env)
  | _, iter _ k init step body, env => Bounded B x k env ∧ (∀ j, Bounded B x (init j) env) ∧
      (∀ s < eval k x env, ∀ j, Bounded B x (step j) (Fin.append env (orbit init step x env s))) ∧
      Bounded B x body (Fin.append env (orbit init step x env (eval k x env)))

section Bounded

variable {B : ℕ} {x : List Bool} {n : ℕ}

@[simp] theorem bounded_v (i : ℕ) (h : i < n) (env : Fin n → ℕ) :
    Bounded B x (v i h) env ↔ env ⟨i, h⟩ < B := Iff.rfl

@[simp 1100] theorem bounded_v_append {m : ℕ} (i : ℕ) (h : i < n + m) (env : Fin n → ℕ)
    (acc : Fin m → ℕ) :
    Bounded B x (v i h) (Fin.append env acc) ↔
      (if hi : i < n then env ⟨i, hi⟩ else acc ⟨i - n, by omega⟩) < B := by
  rw [bounded_v, append_mk]

@[simp] theorem bounded_var (i : Fin n) (env : Fin n → ℕ) :
    Bounded B x (var i) env ↔ env i < B := Iff.rfl

@[simp] theorem bounded_const (c : ℕ) (env : Fin n → ℕ) :
    Bounded B x (const c) env ↔ c < B := Iff.rfl

@[simp] theorem bounded_len (env : Fin n → ℕ) :
    Bounded B x (len : Tm n) env ↔ x.length < B := Iff.rfl

@[simp] theorem bounded_read (a : Tm n) (env : Fin n → ℕ) :
    Bounded B x (read a) env ↔ Bounded B x a env ∧ 2 < B := Iff.rfl

@[simp] theorem bounded_add (a b : Tm n) (env : Fin n → ℕ) :
    Bounded B x (add a b) env ↔
      Bounded B x a env ∧ Bounded B x b env ∧ eval a x env + eval b x env < B := Iff.rfl

@[simp] theorem bounded_sub (a b : Tm n) (env : Fin n → ℕ) :
    Bounded B x (sub a b) env ↔ Bounded B x a env ∧ Bounded B x b env := Iff.rfl

@[simp] theorem bounded_half (a : Tm n) (env : Fin n → ℕ) :
    Bounded B x (half a) env ↔ Bounded B x a env := Iff.rfl

@[simp] theorem bounded_ltb (a b : Tm n) (env : Fin n → ℕ) :
    Bounded B x (ltb a b) env ↔ Bounded B x a env ∧ Bounded B x b env ∧ 1 < B := Iff.rfl

@[simp] theorem bounded_ite (c a b : Tm n) (env : Fin n → ℕ) :
    Bounded B x (ite c a b) env ↔ Bounded B x c env ∧
      (if eval c x env = 0 then Bounded B x b env else Bounded B x a env) := Iff.rfl

@[simp] theorem bounded_iter {m : ℕ} (k : Tm n) (init : Fin m → Tm n)
    (step : Fin m → Tm (n + m)) (body : Tm (n + m)) (env : Fin n → ℕ) :
    Bounded B x (iter m k init step body) env ↔ Bounded B x k env ∧
      (∀ j, Bounded B x (init j) env) ∧
      (∀ s < eval k x env, ∀ j,
        Bounded B x (step j) (Fin.append env (orbit init step x env s))) ∧
      Bounded B x body (Fin.append env (orbit init step x env (eval k x env))) := Iff.rfl

/-- **Bounded terms have bounded values.** If `Bounded B x t env`, then the value of `t` is
below `B`. -/
theorem eval_lt : ∀ {n : ℕ} {t : Tm n} {env : Fin n → ℕ},
    Bounded B x t env → eval t x env < B
  | _, var _, _, h => h
  | _, const _, _, h => h
  | _, len, _, h => h
  | _, read a, env, h => by
      simp only [Bounded] at h; simp only [eval, sym]; split <;> omega
  | _, add _ _, _, h => h.2.2
  | _, sub a b, env, h => by
      simp only [eval]; have := eval_lt h.1; omega
  | _, half a, env, h => by
      simp only [eval]; have := eval_lt (t := a) h; omega
  | _, ltb a b, env, h => by
      have := h.2.2; simp only [eval]; split <;> omega
  | _, ite c a b, env, h => by
      simp only [Bounded] at h
      simp only [eval]
      split
      · rename_i hc; simp only [hc, ite_true] at h; exact eval_lt h.2
      · rename_i hc; simp only [hc, ite_false] at h; exact eval_lt h.2
  | _, iter _ k init step body, env, h => by
      simp only [Bounded] at h; simp only [eval]; exact eval_lt h.2.2.2

end Bounded

/-! ### Renaming variables -/

/-- **Lifting a renaming past accumulators.** The renaming `Fin (n + m) → Fin (n' + m)` that
applies `f` to the first `n` variables and keeps the last `m`. -/
def liftRen {n n' : ℕ} (m : ℕ) (f : Fin n → Fin n') : Fin (n + m) → Fin (n' + m) :=
  Fin.addCases (fun i => Fin.castAdd m (f i)) fun j => Fin.natAdd n' j

theorem append_comp_liftRen {n n' m : ℕ} (f : Fin n → Fin n') (env : Fin n' → ℕ)
    (acc : Fin m → ℕ) : Fin.append env acc ∘ liftRen m f = Fin.append (env ∘ f) acc := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [liftRen, Fin.append_left]
  · simp [liftRen, Fin.append_right]

/-- **Renaming the variables of a term.** `rename f t` replaces each variable `i` of `t` by
`f i`. -/
def rename : {n n' : ℕ} → (Fin n → Fin n') → Tm n → Tm n'
  | _, _, f, var i => var (f i)
  | _, _, _, const c => const c
  | _, _, _, len => len
  | _, _, f, read a => read (rename f a)
  | _, _, f, add a b => add (rename f a) (rename f b)
  | _, _, f, sub a b => sub (rename f a) (rename f b)
  | _, _, f, half a => half (rename f a)
  | _, _, f, ltb a b => ltb (rename f a) (rename f b)
  | _, _, f, ite c a b => ite (rename f c) (rename f a) (rename f b)
  | _, _, f, iter m k init step body =>
      iter m (rename f k) (fun j => rename f (init j)) (fun j => rename (liftRen m f) (step j))
        (rename (liftRen m f) body)

/-- **Values of renamed terms.** The value of `rename f t` in `env` is the value of `t` in
`env ∘ f`. -/
theorem eval_rename : ∀ {n n' : ℕ} (f : Fin n → Fin n') (t : Tm n) (x : List Bool)
    (env : Fin n' → ℕ), eval (rename f t) x env = eval t x (env ∘ f)
  | _, _, _, var _, _, _ => rfl
  | _, _, _, const _, _, _ => rfl
  | _, _, _, len, _, _ => rfl
  | _, _, f, read a, x, env => by simp only [rename, eval, eval_rename f a]
  | _, _, f, add a b, x, env => by simp only [rename, eval, eval_rename f a, eval_rename f b]
  | _, _, f, sub a b, x, env => by simp only [rename, eval, eval_rename f a, eval_rename f b]
  | _, _, f, half a, x, env => by simp only [rename, eval, eval_rename f a]
  | _, _, f, ltb a b, x, env => by simp only [rename, eval, eval_rename f a, eval_rename f b]
  | _, _, f, ite c a b, x, env => by
      simp only [rename, eval, eval_rename f a, eval_rename f b, eval_rename f c]
  | _, _, f, iter m k init step body, x, env => by
      have hF : (fun (acc : Fin m → ℕ) j =>
          eval (rename (liftRen m f) (step j)) x (Fin.append env acc)) =
          fun acc j => eval (step j) x (Fin.append (env ∘ f) acc) := by
        funext acc j
        rw [eval_rename, append_comp_liftRen]
      simp only [rename, eval, eval_rename (liftRen m f) body, eval_rename f k,
        eval_rename f (init _), append_comp_liftRen]
      rw [hF]

/-- **Bounds of renamed terms.** `rename f t` is bounded in `env` iff `t` is bounded in
`env ∘ f`. -/
theorem bounded_rename {B : ℕ} : ∀ {n n' : ℕ} (f : Fin n → Fin n') (t : Tm n) (x : List Bool)
    (env : Fin n' → ℕ), Bounded B x (rename f t) env ↔ Bounded B x t (env ∘ f)
  | _, _, _, var _, _, _ => Iff.rfl
  | _, _, _, const _, _, _ => Iff.rfl
  | _, _, _, len, _, _ => Iff.rfl
  | _, _, f, read a, x, env => by simp only [rename, Bounded, bounded_rename f a]
  | _, _, f, add a b, x, env => by
      simp only [rename, Bounded, bounded_rename f a, bounded_rename f b, eval_rename]
  | _, _, f, sub a b, x, env => by
      simp only [rename, Bounded, bounded_rename f a, bounded_rename f b]
  | _, _, f, half a, x, env => by simp only [rename, Bounded, bounded_rename f a]
  | _, _, f, ltb a b, x, env => by
      simp only [rename, Bounded, bounded_rename f a, bounded_rename f b]
  | _, _, f, ite c a b, x, env => by
      simp only [rename, Bounded, bounded_rename f a, bounded_rename f b, bounded_rename f c,
        eval_rename]
  | _, _, f, iter m k init step body, x, env => by
      have ho : ∀ s, orbit (fun j => rename f (init j)) (fun j => rename (liftRen m f) (step j))
          x env s = orbit init step x (env ∘ f) s := fun s => by
        simp only [orbit, eval_rename, append_comp_liftRen]
      simp only [rename, Bounded, ho, eval_rename f k, bounded_rename f k,
        bounded_rename f (init _), bounded_rename (liftRen m f) (step _),
        bounded_rename (liftRen m f) body, append_comp_liftRen]

/-! ### Application and closed terms -/

/-- **Application.** For a term `t` with `k` variables and `k` argument terms over `n`
variables, the term over `n` variables whose value is the value of `t` at the values of the
arguments (a loop with `k` accumulators and no rounds). -/
def app {n k : ℕ} (t : Tm k) (args : Fin k → Tm n) : Tm n :=
  iter k (const 0) args (fun j => var (Fin.natAdd n j)) (rename (Fin.natAdd n) t)

@[simp] theorem eval_app {n k : ℕ} (t : Tm k) (args : Fin k → Tm n) (x : List Bool)
    (env : Fin n → ℕ) : eval (app t args) x env = eval t x fun j => eval (args j) x env := by
  simp only [app, eval_iter, eval_const, orbit_zero, eval_rename]
  rw [Fin.append_comp_natAdd]

/-- **Bounds of applications.** `app t args` is bounded iff `0 < B`, every argument is bounded
and `t` is bounded at the values of the arguments. -/
@[simp] theorem bounded_app {B : ℕ} {n k : ℕ} (t : Tm k) (args : Fin k → Tm n) (x : List Bool)
    (env : Fin n → ℕ) :
    Bounded B x (app t args) env ↔ 0 < B ∧ (∀ j, Bounded B x (args j) env) ∧
      Bounded B x t fun j => eval (args j) x env := by
  simp only [app, bounded_iter, bounded_const, eval_const, Nat.not_lt_zero, false_imp_iff,
    implies_true, true_and, orbit_zero, bounded_rename]
  rw [Fin.append_comp_natAdd]

/-- **Closed terms in a context.** A term without variables as a term with `n` variables:
`closed t = rename Fin.elim0 t`. -/
def closed {n : ℕ} (t : Tm 0) : Tm n := rename Fin.elim0 t

@[simp] theorem eval_closed {n : ℕ} (t : Tm 0) (x : List Bool) (env : Fin n → ℕ) :
    eval (closed t) x env = eval t x Fin.elim0 := by
  simp only [closed, eval_rename]
  congr 1
  funext i
  exact i.elim0

@[simp] theorem bounded_closed {B n : ℕ} (t : Tm 0) (x : List Bool) (env : Fin n → ℕ) :
    Bounded B x (closed t) env ↔ Bounded B x t Fin.elim0 := by
  simp only [closed, bounded_rename]
  have : env ∘ Fin.elim0 = Fin.elim0 := by funext i; exact i.elim0
  rw [this]

/-! ### Derived forms -/

section Derived

variable {B : ℕ} {x : List Bool}

/-- **Accumulator variables.** In a term over `n` outer variables followed by `m` accumulators,
`accV j` is accumulator `j`: the variable `var (Fin.natAdd n j)`. -/
def accV {n m : ℕ} (j : Fin m) : Tm (n + m) := var (Fin.natAdd n j)

/-- **Values of accumulator variables.** In `Fin.append env acc`, `accV j` has the value
`acc j`. -/
@[simp] theorem eval_accV {n m : ℕ} (j : Fin m) (x : List Bool) (env : Fin n → ℕ)
    (acc : Fin m → ℕ) : eval (accV j : Tm (n + m)) x (Fin.append env acc) = acc j := by
  simp [accV, Fin.append_right]

/-- **Bounds of accumulator variables.** In `Fin.append env acc`, `accV j` is bounded iff
`acc j < B`. -/
@[simp] theorem bounded_accV {n m : ℕ} (j : Fin m) (env : Fin n → ℕ) (acc : Fin m → ℕ) :
    Bounded B x (accV j : Tm (n + m)) (Fin.append env acc) ↔ acc j < B := by
  simp [accV, Fin.append_right]

/-- **Local definitions.** `letT a body` is `body` with the value of `a` as one more variable:
a loop with one accumulator, started at `a`, and no rounds. -/
def letT {n : ℕ} (a : Tm n) (body : Tm (n + 1)) : Tm n :=
  iter 1 (const 0) (fun _ => a) (fun j => accV j) body

/-- **Values of local definitions.** The value of `letT a body` is the value of `body` with the
variables of `env` followed by the value of `a`. -/
@[simp] theorem eval_letT {n : ℕ} (a : Tm n) (body : Tm (n + 1)) (x : List Bool)
    (env : Fin n → ℕ) :
    eval (letT a body) x env = eval body x (Fin.append env fun _ => eval a x env) := by
  simp only [letT, eval_iter, eval_const, orbit_zero]

/-- **Bounds of local definitions.** If `a` is bounded and `body` is bounded with the value of
`a` as its last variable, then `letT a body` is bounded. -/
theorem bounded_letT {n : ℕ} {a : Tm n} {body : Tm (n + 1)} {env : Fin n → ℕ}
    (ha : Bounded B x a env) (hb : Bounded B x body (Fin.append env fun _ => eval a x env)) :
    Bounded B x (letT a body) env := by
  have h0 : 0 < B := Nat.zero_lt_of_lt (eval_lt ha)
  simp only [letT, bounded_iter, bounded_const, eval_const, orbit_zero]
  exact ⟨h0, fun _ => ha, fun s hs => absurd hs (Nat.not_lt_zero _), hb⟩

/-- **Comparisons as Booleans.** The value of `ltb a b` is `(decide (a < b)).toNat` for the
values `a` and `b` of the two terms. -/
theorem eval_ltb_bool {n : ℕ} (a b : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (ltb a b) x env = (decide (eval a x env < eval b x env)).toNat := by
  rw [eval_ltb]; by_cases h : eval a x env < eval b x env <;> simp [h]

/-- **Bounds of branches by cases.** If the condition `c` is bounded, the branch `t` is bounded
when `c` is nonzero and the branch `e` is bounded when `c` is zero, then `ite c t e` is
bounded. -/
theorem bounded_ite_of {n : ℕ} {c t e : Tm n} {env : Fin n → ℕ} (hc : Bounded B x c env)
    (ht : eval c x env ≠ 0 → Bounded B x t env) (he : eval c x env = 0 → Bounded B x e env) :
    Bounded B x (Tm.ite c t e) env := by
  rw [bounded_ite]
  refine ⟨hc, ?_⟩
  by_cases h : eval c x env = 0
  · simp only [h, ↓reduceIte]; exact he h
  · simp only [h, ↓reduceIte]; exact ht h

/-- **Bounds of branches on a comparison.** If `a` and `b` are bounded, `1 < B`, the branch `t`
is bounded when `a < b` and the branch `e` is bounded otherwise, then `ite (ltb a b) t e` is
bounded. -/
theorem bounded_ite_ltb {n : ℕ} {a b t e : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (hb : Bounded B x b env) (h1 : 1 < B)
    (ht : eval a x env < eval b x env → Bounded B x t env)
    (he : ¬eval a x env < eval b x env → Bounded B x e env) :
    Bounded B x (Tm.ite (ltb a b) t e) env := by
  refine bounded_ite_of (by rw [bounded_ltb]; exact ⟨ha, hb, h1⟩) (fun h => ?_) (fun h => ?_)
  · rw [eval_ltb] at h
    by_cases h' : eval a x env < eval b x env
    · exact ht h'
    · simp [h'] at h
  · rw [eval_ltb] at h
    by_cases h' : eval a x env < eval b x env
    · simp [h'] at h
    · exact he h'

/-- **Nonzero test.** `isSomeAt a = ltb (const 0) a`: `1` if the value of `a` is nonzero, else
`0`. On an option coded as `0` for `none` and `k + 1` for `some k`, it tests `Option.isSome`. -/
def isSomeAt {n : ℕ} (a : Tm n) : Tm n := ltb (const 0) a

/-- **Values of nonzero tests.** The value of `isSomeAt a` is `(decide (0 < a)).toNat` for the
value `a` of the term. -/
theorem eval_isSomeAt {n : ℕ} (a : Tm n) (x : List Bool) (env : Fin n → ℕ) :
    eval (isSomeAt a) x env = (decide (0 < eval a x env)).toNat := by
  rw [isSomeAt, eval_ltb_bool, eval_const]

/-- **Bounds of nonzero tests.** If `a` is bounded and `1 < B`, then `isSomeAt a` is
bounded. -/
theorem bounded_isSomeAt {n : ℕ} {a : Tm n} {env : Fin n → ℕ} (ha : Bounded B x a env)
    (h1 : 1 < B) : Bounded B x (isSomeAt a) env := by
  rw [isSomeAt, bounded_ltb, bounded_const]; exact ⟨by omega, ha, h1⟩

/-- **An input bit.** `bitT` is the bit of `x` at the position given by its variable, as `0` or
`1`, and `0` past the end: the symbol there if its half is `0`, else `0` (`LogReg.sym_bit`). -/
def bitT : Tm 1 := Tm.ite (half (Tm.read (var 0))) (const 0) (Tm.read (var 0))

/-- **Values of input bits.** The value of `bitT` at position `env 0` is
`(x.getD (env 0) false).toNat`. -/
@[simp] theorem eval_bitT (x : List Bool) (env : Fin 1 → ℕ) :
    eval bitT x env = (x.getD (env 0) false).toNat :=
  sym_bit x (env 0)

/-- **Bounds of input bits.** If the position is below `B` and `2 < B`, then `bitT` is
bounded. -/
theorem bounded_bitT {env : Fin 1 → ℕ} (h : env 0 < B) (h2 : 2 < B) :
    Bounded B x bitT env :=
  bounded_ite_of ((bounded_half _ _).2 ((bounded_read _ _).2 ⟨(bounded_var _ _).2 h, h2⟩))
    (fun _ => (bounded_const _ _).2 (by omega))
    (fun _ => (bounded_read _ _).2 ⟨(bounded_var _ _).2 h, h2⟩)

end Derived

end Tm

end Cslib.Complexity.LogReg
