/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LogReg.WP
public import CSLibExt.Computability.Complexity.USTCON.Program.Term
public import Mathlib.Data.Fintype.Basic

/-!
# Compiling terms to log-space register programs

A compiler from the terms of `Program.Term` to the register programs of `LogReg.Basic`, and its
correctness: the compiled program of a closed term `t`, run on an input `x` with all registers
`0`, ends with the value of `t` in its output register, by a run whose registers stay below any
bound `B` for which the evaluation of `t` is bounded (`Tm.Bounded`).

## Design

Registers are addressed by natural numbers, mapped into `Fin R` by `reg` (reduction modulo `R`);
every address used is below `R`. `t.compile ρ o f` keeps variable `i` in register `ρ i`, writes
the value of `t` to register `o` and uses the registers `f, f + 1, …, f + t.need - 1` as scratch.
The specification (`Tm.compile_spec`) has a frame condition: the compiled program changes no
register below `f` other than `o`. A loop `iter m k init step body` keeps its counter in
register `f`, a zero in `f + 1`, its accumulators in `f + 2 + j`, the new accumulator values of a
round in `f + 2 + m + j`, and compiles its subterms with scratch from `f + 2 + 2 m`; it runs as a
counting loop (`LogReg.forLoop`), whose correctness is the counting-loop rule `WP.forLoopI`.

## Main definitions

* `Cslib.Complexity.USTCON.Program.Tm.need`: the number of scratch registers of a term.
* `Cslib.Complexity.USTCON.Program.Tm.compile`: the compiler.

## Main results

* `Cslib.Complexity.USTCON.Program.Tm.compile_spec`: correctness of the compiler.
* `Cslib.Complexity.USTCON.Program.Tm.exists_program`: every closed term is computed by a
  register program within the bound of its evaluation.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Cslib.Complexity.LogReg Function

/-! ### Registers by number -/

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

/-- **Input symbols are at most `2`.** -/
theorem sym_le_two (x : List Bool) (j : ℕ) : sym x j ≤ 2 := by
  unfold sym; split <;> omega

/-! ### Sequences and constants -/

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

/-! ### The compiler -/

namespace Tm

/-- **Scratch registers of a term.** `need t` registers from `f` on suffice as scratch for
`compile t ρ o f`: none for variables, constants and the length, one more than the operand for
`read`, two more than the operands for `add`, `sub`, `ltb` and `ite`, and `2 m + 2` more than
the subterms for a loop with `m` accumulators. -/
def need : {n : ℕ} → Tm n → ℕ
  | _, var _ => 0
  | _, const _ => 0
  | _, len => 0
  | _, read a => need a + 1
  | _, add a b => max (need a) (need b) + 2
  | _, sub a b => max (need a) (need b) + 2
  | _, half a => need a
  | _, ltb a b => max (need a) (need b) + 2
  | _, ite c a b => max (need c) (max (need a) (need b)) + 2
  | _, iter m k init step body =>
      max (need k) (max (Finset.univ.sup fun j => need (init j))
        (max (Finset.univ.sup fun j => need (step j)) (need body))) + (2 * m + 2)

/-- **The compiler.** `compile t ρ o f`, for a term `t` whose variable `i` is held in register
`ρ i`, writes the value of `t` to register `o`, using the registers from `f` on as scratch:
* `var i`: copy register `ρ i`; `const c`: `constProg`; `len`: read the length;
* `read a`: `a` to `f`, then read the symbol at that position;
* `add a b`, `sub a b`: `a` to `f`, `b` to `f + 1`, then add or subtract;
* `half a`: `a` to `o`, then halve;
* `ltb a b`: `a` to `f`, `b` to `f + 1`, then set `o` to `1` or `0` by a branch;
* `ite c a b`: `c` to `f`, `0` to `f + 1`, then `b` or `a` to `o` by a branch on equality;
* `iter m k init step body`: `k` to the counter `f`, `0` to `f + 1`, each `init j` to the
  accumulator `f + 2 + j`, then a counting loop on `f` whose round writes each `step j` to
  `f + 2 + m + j` and copies these values to the accumulators, then `body` to `o`; the
  subterms use scratch from `f + 2 + 2 m`. -/
def compile {R : ℕ} [NeZero R] : {n : ℕ} → Tm n → (Fin n → ℕ) → ℕ → ℕ → Stmt R
  | _, var i, ρ, o, _ => .prim (.copy (reg o) (reg (ρ i)))
  | _, const c, _, o, _ => constProg o c
  | _, len, _, o, _ => .prim (.len (reg o))
  | _, read a, ρ, o, f => .seq (compile a ρ f (f + 1)) (.prim (.read (reg o) (reg f)))
  | _, add a b, ρ, o, f =>
      .seq (compile a ρ f (f + 2))
        (.seq (compile b ρ (f + 1) (f + 2)) (.prim (.add (reg o) (reg f) (reg (f + 1)))))
  | _, sub a b, ρ, o, f =>
      .seq (compile a ρ f (f + 2))
        (.seq (compile b ρ (f + 1) (f + 2)) (.prim (.sub (reg o) (reg f) (reg (f + 1)))))
  | _, half a, ρ, o, f => .seq (compile a ρ o f) (.prim (.half (reg o)))
  | _, ltb a b, ρ, o, f =>
      .seq (compile a ρ f (f + 2))
        (.seq (compile b ρ (f + 1) (f + 2))
          (.ite (.lt (reg f) (reg (f + 1)))
            (.seq (.prim (.zero (reg o))) (.prim (.inc (reg o)))) (.prim (.zero (reg o)))))
  | _, ite c a b, ρ, o, f =>
      .seq (compile c ρ f (f + 2))
        (.seq (.prim (.zero (reg (f + 1))))
          (.ite (.eq (reg f) (reg (f + 1))) (compile b ρ o f) (compile a ρ o f)))
  | _, iter m k init step body, ρ, o, f =>
      .seq (compile k ρ f (f + 2 + 2 * m))
        (.seq (.prim (.zero (reg (f + 1))))
          (.seq (seqFin m fun j => compile (init j) ρ (f + 2 + j) (f + 2 + 2 * m))
            (.seq
              (forLoop (reg (f + 1)) (reg f)
                (.seq
                  (seqFin m fun j =>
                    compile (step j) (Fin.append ρ fun j : Fin m => f + 2 + (j : ℕ))
                      (f + 2 + m + j) (f + 2 + 2 * m))
                  (seqFin m fun j => .prim (.copy (reg (f + 2 + j)) (reg (f + 2 + m + j))))))
              (compile body (Fin.append ρ fun j : Fin m => f + 2 + (j : ℕ)) o
                (f + 2 + 2 * m)))))

/-! ### Correctness -/

/-- **Specification of the compiled program of a term.** `Spec R x B t`: for every placement
`ρ` of the variables below `f` and away from the output register `o < f`, with `f + need t ≤ R`,
from every bounded register file `σ` holding the environment `env` at `ρ` in which `t` is
bounded, the compiled program ends with the value of `t` in `o` and every register below `f`
other than `o` unchanged. -/
def Spec (R : ℕ) [NeZero R] (x : List Bool) (B : ℕ) {n : ℕ} (t : Tm n) : Prop :=
  ∀ (ρ : Fin n → ℕ) (o f : ℕ) (env : Fin n → ℕ) (σ : Regs R), (∀ i, ρ i < f) →
    (∀ i, ρ i ≠ o) → o < f → f + t.need ≤ R → Bdd B σ → (∀ i, σ (reg (ρ i)) = env i) →
    t.Bounded B x env →
    WP x B (t.compile ρ o f) σ fun σ' => σ' (reg o) = t.eval x env ∧
      ∀ r, r < f → r ≠ o → σ' (reg r) = σ (reg r)

variable {R : ℕ} [NeZero R] {x : List Bool} {B : ℕ}

/-- **Variables.** `compile (var i)` copies register `ρ i` to `o`. -/
theorem spec_var {n : ℕ} (i : Fin n) : Spec R x B (var i) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  have hoR : o < R := by omega
  refine WP.copy hσ ⟨by rw [update_self]; exact henv i, fun r hr hro => ?_⟩
  exact update_reg_ne σ hoR (by omega) hro _

/-- **Constants.** `compile (const c)` writes `c` to `o`. -/
theorem spec_const {n : ℕ} (c : ℕ) : Spec R x B (const c : Tm n) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_const] at hb
  have hoR : o < R := by omega
  refine (constProg_spec o c σ hσ hb).mono fun σ' h => ?_
  subst h
  exact ⟨by rw [update_self]; rfl, fun r hr hro => update_reg_ne σ hoR (by omega) hro _⟩

/-- **The input length.** `compile len` writes `|x|` to `o`. -/
theorem spec_len {n : ℕ} : Spec R x B (len : Tm n) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_len] at hb
  have hoR : o < R := by omega
  exact WP.len hσ hb
    ⟨by rw [update_self]; rfl, fun r hr hro => update_reg_ne σ hoR (by omega) hro _⟩

/-- **Input symbols.** If `a` meets `Spec`, so does `read a`. -/
theorem spec_read {n : ℕ} {a : Tm n} (ha : Spec R x B a) : Spec R x B (read a) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_read] at hb
  have hoR : o < R := by omega
  refine WP.seq (((ha ρ f (f + 1) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hσ henv hb.1).and_bdd).mono
    fun σ₁ ⟨⟨h1, hk⟩, hb1⟩ => ?_)
  refine WP.read hb1 (by have := sym_le_two x (σ₁ (reg f)); omega) ⟨?_, fun r hr hro => ?_⟩
  · rw [update_self, h1]; rfl
  · rw [update_reg_ne σ₁ hoR (by omega) hro]
    exact hk r (by omega) (by omega)

/-- **Sums.** If `a` and `b` meet `Spec`, so does `add a b`. -/
theorem spec_add {n : ℕ} {a b : Tm n} (ha : Spec R x B a) (hb' : Spec R x B b) :
    Spec R x B (add a b) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_add] at hb
  have e1 := le_max_left a.need b.need
  have e2 := le_max_right a.need b.need
  have hoR : o < R := by omega
  refine WP.seq (((ha ρ f (f + 2) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hσ henv hb.1).and_bdd).mono
    fun σ₁ ⟨⟨ha1, hk1⟩, hb1⟩ => ?_)
  have henv1 : ∀ i, σ₁ (reg (ρ i)) = env i := fun i => by
    have := hρ i; rw [hk1 _ (by omega) (by omega)]; exact henv i
  refine WP.seq (((hb' ρ (f + 1) (f + 2) env σ₁ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hb1 henv1 hb.2.1).and_bdd).mono
    fun σ₂ ⟨⟨hb2v, hk2⟩, hb2⟩ => ?_)
  have hf2 : σ₂ (reg f) = eval a x env := by rw [hk2 f (by omega) (by omega)]; exact ha1
  refine WP.add hb2 (by rw [hf2, hb2v]; exact hb.2.2) ⟨?_, fun r hr hro => ?_⟩
  · rw [update_self, hf2, hb2v]; rfl
  · rw [update_reg_ne σ₂ hoR (by omega) hro, hk2 r (by omega) (by omega),
      hk1 r (by omega) (by omega)]

/-- **Truncated differences.** If `a` and `b` meet `Spec`, so does `sub a b`. -/
theorem spec_sub {n : ℕ} {a b : Tm n} (ha : Spec R x B a) (hb' : Spec R x B b) :
    Spec R x B (sub a b) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_sub] at hb
  have e1 := le_max_left a.need b.need
  have e2 := le_max_right a.need b.need
  have hoR : o < R := by omega
  refine WP.seq (((ha ρ f (f + 2) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hσ henv hb.1).and_bdd).mono
    fun σ₁ ⟨⟨ha1, hk1⟩, hb1⟩ => ?_)
  have henv1 : ∀ i, σ₁ (reg (ρ i)) = env i := fun i => by
    have := hρ i; rw [hk1 _ (by omega) (by omega)]; exact henv i
  refine WP.seq (((hb' ρ (f + 1) (f + 2) env σ₁ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hb1 henv1 hb.2).and_bdd).mono
    fun σ₂ ⟨⟨hb2v, hk2⟩, hb2⟩ => ?_)
  have hf2 : σ₂ (reg f) = eval a x env := by rw [hk2 f (by omega) (by omega)]; exact ha1
  refine WP.sub hb2 ⟨?_, fun r hr hro => ?_⟩
  · rw [update_self, hf2, hb2v]; rfl
  · rw [update_reg_ne σ₂ hoR (by omega) hro, hk2 r (by omega) (by omega),
      hk1 r (by omega) (by omega)]

/-- **Halves.** If `a` meets `Spec`, so does `half a`. -/
theorem spec_half {n : ℕ} {a : Tm n} (ha : Spec R x B a) : Spec R x B (half a) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_half] at hb
  have hoR : o < R := by omega
  refine WP.seq (((ha ρ o f env σ hρ hρo hof hR hσ henv hb).and_bdd).mono
    fun σ₁ ⟨⟨h1, hk⟩, hb1⟩ => ?_)
  refine WP.half hb1 ⟨?_, fun r hr hro => ?_⟩
  · rw [update_self, h1]; rfl
  · rw [update_reg_ne σ₁ hoR (by omega) hro]
    exact hk r hr hro

/-- **Comparisons.** If `a` and `b` meet `Spec`, so does `ltb a b`. -/
theorem spec_ltb {n : ℕ} {a b : Tm n} (ha : Spec R x B a) (hb' : Spec R x B b) :
    Spec R x B (ltb a b) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_ltb] at hb
  have e1 := le_max_left a.need b.need
  have e2 := le_max_right a.need b.need
  have hoR : o < R := by omega
  have hB1 := hb.2.2
  refine WP.seq (((ha ρ f (f + 2) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hσ henv hb.1).and_bdd).mono
    fun σ₁ ⟨⟨ha1, hk1⟩, hb1⟩ => ?_)
  have henv1 : ∀ i, σ₁ (reg (ρ i)) = env i := fun i => by
    have := hρ i; rw [hk1 _ (by omega) (by omega)]; exact henv i
  refine WP.seq (((hb' ρ (f + 1) (f + 2) env σ₁ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hb1 henv1 hb.2.1).and_bdd).mono
    fun σ₂ ⟨⟨hb2v, hk2⟩, hb2⟩ => ?_)
  have hf2 : σ₂ (reg f) = eval a x env := by rw [hk2 f (by omega) (by omega)]; exact ha1
  have hfr : ∀ r, r < f → r ≠ o → σ₂ (reg r) = σ (reg r) := fun r hr hro => by
    rw [hk2 r (by omega) (by omega), hk1 r (by omega) (by omega)]
  refine WP.ite (fun hc => ?_) (fun hc => ?_)
  · simp only [Cond.eval, decide_eq_true_eq] at hc
    rw [hf2, hb2v] at hc
    refine WP.seq (WP.zero hb2 (WP.inc (hb2.update _ (by omega)) (by rw [update_self]; omega)
      ⟨?_, fun r hr hro => ?_⟩))
    · simp [hc]
    · rw [update_reg_ne _ hoR (by omega) hro, update_reg_ne _ hoR (by omega) hro]
      exact hfr r hr hro
  · simp only [Cond.eval, decide_eq_false_iff_not] at hc
    rw [hf2, hb2v] at hc
    refine WP.zero hb2 ⟨?_, fun r hr hro => ?_⟩
    · simp [hc]
    · rw [update_reg_ne _ hoR (by omega) hro]
      exact hfr r hr hro

/-- **Branches.** If `c`, `a` and `b` meet `Spec`, so does `ite c a b`. -/
theorem spec_ite {n : ℕ} {c a b : Tm n} (hc' : Spec R x B c) (ha : Spec R x B a)
    (hb' : Spec R x B b) : Spec R x B (ite c a b) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  simp only [compile]
  simp only [need] at hR
  simp only [bounded_ite] at hb
  have e1 := le_max_left c.need (max a.need b.need)
  have e2 := le_max_right c.need (max a.need b.need)
  have e3 := le_max_left a.need b.need
  have e4 := le_max_right a.need b.need
  have hoR : o < R := by omega
  refine WP.seq (((hc' ρ f (f + 2) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) (by omega) hσ henv hb.1).and_bdd).mono
    fun σ₁ ⟨⟨hc1, hk1⟩, hb1⟩ => ?_)
  refine WP.seq (WP.zero hb1 ?_)
  have hb2 : Bdd B (update σ₁ (reg (f + 1)) 0) := hb1.update _ (Nat.zero_lt_of_lt (hb1 (reg f)))
  generalize hσ₂ : update σ₁ (reg (f + 1)) 0 = σ₂ at hb2
  have hk2 : ∀ r, r < f → r ≠ o → σ₂ (reg r) = σ (reg r) := fun r hr hro => by
    rw [← hσ₂, update_reg_ne σ₁ (by omega) (by omega) (by omega), hk1 r (by omega) (by omega)]
  have henv2 : ∀ i, σ₂ (reg (ρ i)) = env i := fun i => by
    rw [hk2 _ (hρ i) (hρo i)]; exact henv i
  have hf : σ₂ (reg f) = eval c x env := by
    rw [← hσ₂, update_reg_ne σ₁ (by omega) (by omega) (by omega)]; exact hc1
  have hf1 : σ₂ (reg (f + 1)) = 0 := by rw [← hσ₂, update_self]
  refine WP.ite (fun hc => ?_) (fun hc => ?_)
  · simp only [Cond.eval, decide_eq_true_eq] at hc
    rw [hf, hf1] at hc
    have hbb : Bounded B x b env := by simpa [hc] using hb.2
    refine (hb' ρ o f env σ₂ hρ hρo hof (by omega) hb2 henv2 hbb).mono
      fun σ₃ ⟨h3, hk3⟩ => ⟨?_, fun r hr hro => ?_⟩
    · rw [h3, eval_ite]; simp [hc]
    · rw [hk3 r hr hro, hk2 r hr hro]
  · simp only [Cond.eval, decide_eq_false_iff_not] at hc
    rw [hf, hf1] at hc
    have hba : Bounded B x a env := by simpa [hc] using hb.2
    refine (ha ρ o f env σ₂ hρ hρo hof (by omega) hb2 henv2 hba).mono
      fun σ₃ ⟨h3, hk3⟩ => ⟨?_, fun r hr hro => ?_⟩
    · rw [h3, eval_ite]; simp [hc]
    · rw [hk3 r hr hro, hk2 r hr hro]

/-- **Scratch space of the subterms of a loop.** -/
theorem need_iter_le {n m : ℕ} {k : Tm n} {init : Fin m → Tm n} {step : Fin m → Tm (n + m)}
    {body : Tm (n + m)} {f R : ℕ} (h : f + (iter m k init step body).need ≤ R) :
    f + 2 + 2 * m + k.need ≤ R ∧ (∀ j, f + 2 + 2 * m + (init j).need ≤ R) ∧
      (∀ j, f + 2 + 2 * m + (step j).need ≤ R) ∧ f + 2 + 2 * m + body.need ≤ R := by
  simp only [need] at h
  have hi : ∀ j, (init j).need ≤ Finset.univ.sup fun j => (init j).need := fun j =>
    Finset.le_sup (f := fun j => (init j).need) (Finset.mem_univ j)
  have hs : ∀ j, (step j).need ≤ Finset.univ.sup fun j => (step j).need := fun j =>
    Finset.le_sup (f := fun j => (step j).need) (Finset.mem_univ j)
  have e1 := le_max_left k.need (max (Finset.univ.sup fun j => (init j).need)
    (max (Finset.univ.sup fun j => (step j).need) body.need))
  have e2 := le_max_right k.need (max (Finset.univ.sup fun j => (init j).need)
    (max (Finset.univ.sup fun j => (step j).need) body.need))
  have e3 := le_max_left (Finset.univ.sup fun j => (init j).need)
    (max (Finset.univ.sup fun j => (step j).need) body.need)
  have e4 := le_max_right (Finset.univ.sup fun j => (init j).need)
    (max (Finset.univ.sup fun j => (step j).need) body.need)
  have e5 := le_max_left (Finset.univ.sup fun j => (step j).need) body.need
  have e6 := le_max_right (Finset.univ.sup fun j => (step j).need) body.need
  refine ⟨by omega, fun j => ?_, fun j => ?_, by omega⟩
  · have := hi j; omega
  · have := hs j; omega

/-- **Registers of an extended placement are below a bound.** -/
theorem append_lt {n m : ℕ} (ρ : Fin n → ℕ) (c g : ℕ) (h1 : ∀ i, ρ i < g) (h2 : c + m ≤ g) :
    ∀ i, Fin.append ρ (fun j : Fin m => c + (j : ℕ)) i < g := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact h1 i
  · rw [Fin.append_right]; have := j.isLt; omega

/-- **Registers of an extended placement avoid a register.** -/
theorem append_ne {n m : ℕ} (ρ : Fin n → ℕ) (c v : ℕ) (h1 : ∀ i, ρ i ≠ v)
    (h2 : ∀ j : Fin m, c + (j : ℕ) ≠ v) :
    ∀ i, Fin.append ρ (fun j : Fin m => c + (j : ℕ)) i ≠ v := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; exact h1 i
  · rw [Fin.append_right]; exact h2 j

/-- **Extended environments in registers.** If the registers `ρ` hold `env` and the registers
`c + j` hold `a j`, then the extended placement holds `Fin.append env a`. -/
theorem env_append {n m : ℕ} (ρ : Fin n → ℕ) (c : ℕ) (env : Fin n → ℕ) (a : Fin m → ℕ)
    (τ : Regs R) (h1 : ∀ i, τ (reg (ρ i)) = env i) (h2 : ∀ j : Fin m, τ (reg (c + j)) = a j) :
    ∀ i, τ (reg (Fin.append ρ (fun j : Fin m => c + (j : ℕ)) i)) = Fin.append env a i := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact h1 i
  · simp only [Fin.append_right]; exact h2 j

/-- **One round of a compiled loop.** From a bounded state whose accumulator registers
`f + 2 + j` hold `a`, the round of the compiled loop ends with `step j` evaluated at `a` in the
accumulators and the registers below `f + 2` unchanged. -/
theorem spec_round {n m : ℕ} {step : Fin m → Tm (n + m)} (hstep : ∀ j, Spec R x B (step j))
    {ρ : Fin n → ℕ} {o f : ℕ} {env : Fin n → ℕ} {σ : Regs R} (a : Fin m → ℕ)
    (hρ : ∀ i, ρ i < f) (hρo : ∀ i, ρ i ≠ o) (hN : ∀ j, f + 2 + 2 * m + (step j).need ≤ R)
    (hgR : f + 2 + 2 * m ≤ R) (hbs : ∀ j, Bounded B x (step j) (Fin.append env a))
    (henv : ∀ i, σ (reg (ρ i)) = env i)
    (τ : Regs R) (hτ : Bdd B τ) (hfr : ∀ r, r < f → r ≠ o → τ (reg r) = σ (reg r))
    (hacc : ∀ j : Fin m, τ (reg (f + 2 + j)) = a j) :
    WP x B (.seq
        (seqFin m fun j => compile (step j) (Fin.append ρ fun j : Fin m => f + 2 + (j : ℕ))
          (f + 2 + m + j) (f + 2 + 2 * m))
        (seqFin m fun j => .prim (.copy (reg (f + 2 + j)) (reg (f + 2 + m + j))))) τ
      fun τ' => (∀ r, r < f + 2 → τ' (reg r) = τ (reg r)) ∧
        ∀ j : Fin m, τ' (reg (f + 2 + j)) = eval (step j) x (Fin.append env a) := by
  refine WP.seq ((wp_seqFin (fun j τ' => Bdd B τ' ∧
      (∀ r, r < f + 2 + m → τ' (reg r) = τ (reg r)) ∧
      ∀ j' : Fin m, (j' : ℕ) < j → τ' (reg (f + 2 + m + j')) = eval (step j') x (Fin.append env a))
    m _ τ (fun j τ₁ ⟨hb1, hfr1, ht1⟩ => ?_) hτ
    ⟨hτ, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).mono
    fun τ₁ ⟨hb1, hfr1, ht1⟩ => ?_)
  · have hj := j.isLt
    refine ((hstep j (Fin.append ρ fun j : Fin m => f + 2 + (j : ℕ)) (f + 2 + m + j)
      (f + 2 + 2 * m) (Fin.append env a) τ₁
      (append_lt ρ (f + 2) _ (fun i => by have := hρ i; omega) (by omega))
      (append_ne ρ (f + 2) _ (fun i => by have := hρ i; omega)
        (fun j' => by have := j'.isLt; omega)) (by omega) (hN j) hb1
      (env_append ρ (f + 2) env a τ₁
        (fun i => by
          rw [hfr1 _ (by have := hρ i; omega)]; exact (hfr _ (hρ i) (hρo i)).trans (henv i))
        (fun j' => by have := j'.isLt; rw [hfr1 _ (by omega)]; exact hacc j'))
      (hbs j)).and_bdd).mono fun τ₂ ⟨⟨hv, hfr2⟩, hb2⟩ => ⟨hb2, fun r hr => ?_, fun j' hj' => ?_⟩
    · rw [hfr2 r (by omega) (by omega)]; exact hfr1 r hr
    · have := j'.isLt
      by_cases hjj : (j' : ℕ) = j
      · have : j' = j := Fin.ext hjj
        subst this; exact hv
      · rw [hfr2 _ (by omega) (by omega)]; exact ht1 j' (by omega)
  · refine (wp_seqFin (fun j τ' => Bdd B τ' ∧ (∀ r, r < f + 2 → τ' (reg r) = τ (reg r)) ∧
        (∀ j' : Fin m, τ' (reg (f + 2 + m + j')) = eval (step j') x (Fin.append env a)) ∧
        ∀ j' : Fin m, (j' : ℕ) < j → τ' (reg (f + 2 + j')) = eval (step j') x (Fin.append env a))
      m _ τ₁ (fun j τ₂ ⟨hb2, hfr2, ht2, ha2⟩ => ?_) hb1
      ⟨hb1, fun r hr => hfr1 r (by omega), fun j' => ht1 j' j'.isLt,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩).mono
      fun τ₃ ⟨_, hfr3, _, ha3⟩ => ⟨hfr3, fun j => ha3 j j.isLt⟩
    have hj := j.isLt
    refine WP.copy hb2 ⟨hb2.update _ (hb2 _), fun r hr => ?_, fun j' => ?_, fun j' hj' => ?_⟩
    · rw [update_reg_ne _ (by omega) (by omega) (by omega)]; exact hfr2 r hr
    · have := j'.isLt
      rw [update_reg_ne _ (by omega) (by omega) (by omega)]; exact ht2 j'
    · have := j'.isLt
      by_cases hjj : (j' : ℕ) = j
      · have : j' = j := Fin.ext hjj
        subst this; rw [update_self]; exact ht2 _
      · rw [update_reg_ne _ (by omega) (by omega) (by omega)]; exact ha2 j' (by omega)

/-- **Loops.** If `k`, every `init j`, every `step j` and `body` meet `Spec`, so does
`iter m k init step body`. -/
theorem spec_iter {n m : ℕ} {k : Tm n} {init : Fin m → Tm n} {step : Fin m → Tm (n + m)}
    {body : Tm (n + m)} (hk : Spec R x B k) (hinit : ∀ j, Spec R x B (init j))
    (hstep : ∀ j, Spec R x B (step j)) (hbody : Spec R x B body) :
    Spec R x B (iter m k init step body) := by
  intro ρ o f env σ hρ hρo hof hR hσ henv hb
  obtain ⟨hNk, hNi, hNs, hNb⟩ := need_iter_le hR
  simp only [compile]
  simp only [bounded_iter] at hb
  obtain ⟨hbk, hbi, hbs, hbb⟩ := hb
  have hgR : f + 2 + 2 * m ≤ R := by omega
  have hoR : o < R := by omega
  -- the counter
  refine WP.seq (((hk ρ f (f + 2 + 2 * m) env σ (fun i => by have := hρ i; omega)
    (fun i => by have := hρ i; omega) (by omega) hNk hσ henv hbk).and_bdd).mono
    fun σ₁ ⟨⟨hk1, hfr1⟩, hb1⟩ => ?_)
  -- the zero register
  refine WP.seq (WP.zero hb1 ?_)
  have hb2 : Bdd B (update σ₁ (reg (f + 1)) 0) := hb1.update _ (Nat.zero_lt_of_lt (hb1 (reg f)))
  generalize hσ₂ : update σ₁ (reg (f + 1)) 0 = σ₂ at hb2
  have hfr2 : ∀ r, r < f → r ≠ o → σ₂ (reg r) = σ (reg r) := fun r hr hro => by
    rw [← hσ₂, update_reg_ne σ₁ (by omega) (by omega) (by omega), hfr1 r (by omega) (by omega)]
  have hf2 : σ₂ (reg f) = eval k x env := by
    rw [← hσ₂, update_reg_ne σ₁ (by omega) (by omega) (by omega)]; exact hk1
  have hz2 : σ₂ (reg (f + 1)) = 0 := by rw [← hσ₂, update_self]
  -- the accumulators
  refine WP.seq ((wp_seqFin (fun j τ => Bdd B τ ∧
      (∀ r, r < f → r ≠ o → τ (reg r) = σ (reg r)) ∧ τ (reg f) = eval k x env ∧
      τ (reg (f + 1)) = 0 ∧
      ∀ j' : Fin m, (j' : ℕ) < j → τ (reg (f + 2 + j')) = eval (init j') x env)
    m _ σ₂ (fun j τ ⟨hbτ, hfrτ, hkτ, hzτ, haτ⟩ => ?_) hb2
    ⟨hb2, hfr2, hf2, hz2, fun _ h => absurd h (Nat.not_lt_zero _)⟩).mono
    fun σ₃ ⟨hb3, hfr3, hk3, hz3, ha3⟩ => ?_)
  · have hj := j.isLt
    refine ((hinit j ρ (f + 2 + j) (f + 2 + 2 * m) env τ (fun i => by have := hρ i; omega)
      (fun i => by have := hρ i; omega) (by omega) (hNi j) hbτ
      (fun i => (hfrτ _ (hρ i) (hρo i)).trans (henv i)) (hbi j)).and_bdd).mono
      fun τ' ⟨⟨hv, hfr⟩, hbτ'⟩ => ⟨hbτ', fun r hr hro => ?_, ?_, ?_, fun j' hj' => ?_⟩
    · rw [hfr r (by omega) (by omega)]; exact hfrτ r hr hro
    · rw [hfr f (by omega) (by omega)]; exact hkτ
    · rw [hfr (f + 1) (by omega) (by omega)]; exact hzτ
    · have := j'.isLt
      by_cases hjj : (j' : ℕ) = j
      · have : j' = j := Fin.ext hjj
        subst this; exact hv
      · rw [hfr _ (by omega) (by omega)]; exact haτ j' (by omega)
  -- the loop
  refine WP.seq (((WP.forLoopI (z := reg (f + 1)) (k := reg f)
    (reg_ne (by omega) (by omega) (by omega))
    (fun (a : Fin m → ℕ) τ => (∀ r, r < f → r ≠ o → τ (reg r) = σ (reg r)) ∧
      ∀ j : Fin m, τ (reg (f + 2 + j)) = a j)
    (fun acc j => eval (step j) x (Fin.append env acc)) (eval k x env)
    (a := fun j => eval (init j) x env)
    (fun a τ v ⟨h1, h2⟩ => ⟨fun r hr hro => by
        rw [update_reg_ne τ (by omega) (by omega) (by omega)]; exact h1 r hr hro,
      fun j => by
        have := j.isLt
        rw [update_reg_ne τ (by omega) (by omega) (by omega)]; exact h2 j⟩)
    (fun i hi τ hbτ ⟨hfrτ, haccτ⟩ hzτ _ =>
      (spec_round hstep _ hρ hρo hNs hgR (hbs i hi) henv τ hbτ hfrτ haccτ).mono
        fun τ' ⟨h1, h2⟩ => ⟨⟨fun r hr hro => (h1 r (by omega)).trans (hfrτ r hr hro), h2⟩,
          h1 f (by omega), (h1 (f + 1) (by omega)).trans hzτ⟩)
    hb3 ⟨hfr3, fun j => ha3 j j.isLt⟩ hk3 hz3).and_bdd).mono
    fun σ₄ ⟨⟨⟨hfr4, hacc4⟩, _, _⟩, hb4⟩ => ?_)
  -- the body
  refine (hbody (Fin.append ρ fun j : Fin m => f + 2 + (j : ℕ)) o (f + 2 + 2 * m)
    (Fin.append env (orbit init step x env (eval k x env))) σ₄
    (append_lt ρ (f + 2) _ (fun i => by have := hρ i; omega) (by omega))
    (append_ne ρ (f + 2) o hρo (fun j => by omega)) (by omega) hNb hb4
    (env_append ρ (f + 2) env _ σ₄ (fun i => (hfr4 _ (hρ i) (hρo i)).trans (henv i)) hacc4)
    hbb).mono fun σ₅ ⟨hv, hfr5⟩ => ⟨?_, fun r hr hro => ?_⟩
  · rw [hv, eval_iter]
  · rw [hfr5 r (by omega) hro]; exact hfr4 r hr hro

/-- **Correctness of the compiler, as a specification.** Every term satisfies `Spec`. -/
theorem spec : ∀ {n : ℕ} (t : Tm n), Spec R x B t
  | _, var i => spec_var i
  | _, const c => spec_const c
  | _, len => spec_len
  | _, read a => spec_read (spec a)
  | _, add a b => spec_add (spec a) (spec b)
  | _, sub a b => spec_sub (spec a) (spec b)
  | _, half a => spec_half (spec a)
  | _, ltb a b => spec_ltb (spec a) (spec b)
  | _, ite c a b => spec_ite (spec c) (spec a) (spec b)
  | _, iter _ k init step body =>
      spec_iter (spec k) (fun j => spec (init j)) (fun j => spec (step j)) (spec body)

/-- **Correctness of the compiler.** Let the variables of `t` be held in registers `ρ i < f`,
none of them the output register `o < f`, with `f + need t ≤ R`. From a register file `σ`
bounded by `B` that holds `env` at `ρ`, if the evaluation of `t` in `env` is bounded by `B`,
then `compile t ρ o f` runs within the bound `B` and ends with the value of `t` in register `o`
and every register below `f` other than `o` unchanged. -/
theorem compile_spec {n : ℕ} (t : Tm n) (ρ : Fin n → ℕ) (o f : ℕ) (env : Fin n → ℕ)
    (σ : Regs R) (hρ : ∀ i, ρ i < f) (hρo : ∀ i, ρ i ≠ o) (hof : o < f) (hR : f + t.need ≤ R)
    (hσ : Bdd B σ) (henv : ∀ i, σ (reg (ρ i)) = env i) (hb : t.Bounded B x env) :
    WP x B (t.compile ρ o f) σ fun σ' => σ' (reg o) = t.eval x env ∧
      ∀ r, r < f → r ≠ o → σ' (reg r) = σ (reg r) :=
  spec t ρ o f env σ hρ hρo hof hR hσ henv hb

end Tm

/-- **Closed terms are computed by register programs.** For every closed term `t` there are a
number of registers `R`, a program `p` and an output register such that on every input `x` and
for every bound `B` within which the evaluation of `t` stays, `p`, started with all registers
`0`, has a run bounded by `B` that ends with the value of `t` in the output register. -/
theorem Tm.exists_program (t : Tm 0) :
    ∃ (R : ℕ) (p : LogReg.Stmt R) (iOut : Fin R), ∀ (x : List Bool) (B : ℕ),
      t.Bounded B x Fin.elim0 → ∃ σ', LogReg.Exec x B p (fun _ => 0) σ' ∧
        σ' iOut = t.eval x Fin.elim0 := by
  refine ⟨t.need + 1, t.compile Fin.elim0 0 1, reg 0, fun x B hb => ?_⟩
  have hB : 0 < B := Nat.zero_lt_of_lt (Tm.eval_lt hb)
  obtain ⟨σ', he, hv, _⟩ := Tm.compile_spec (R := t.need + 1) t Fin.elim0 0 1 Fin.elim0 (fun _ => 0)
    (fun i => i.elim0) (fun i => i.elim0) Nat.zero_lt_one (by omega) (fun _ => hB)
    (fun i => i.elim0) hb
  exact ⟨σ', he, hv⟩

end Cslib.Complexity.USTCON.Program
