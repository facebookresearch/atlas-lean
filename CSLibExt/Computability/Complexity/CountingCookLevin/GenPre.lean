/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.GenRun
public import CSLibExt.Computability.Complexity.Host

/-!
# Counting Cook–Levin: the uniqueness clauses are emitted in polynomial time

* `pre_run`: from the input length $n$ on counter $N$, the precomputation reaches the emission
  phase with the tableau bounds of the Cook–Levin reduction on the counters.
* `gen_run`: the whole generator emits the uniqueness clauses for those bounds.
* `isPolyTime_extraOf`: the map sending a bit string of length $n$ to the dense encoding of the
  uniqueness clauses for $n$ is polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin.Gen

open MetaMathlibExt MetaMathlibExt.TM2Program Cslib.Complexity.DenseSAT Turing Function
open Cslib.Complexity.CookLevin
open Cslib.Complexity.CookLevin.Family (Layout)
open Cslib.Complexity.CookLevin.CounterView (SK SΓ st st_c st_out emitS incS drainS copyS
  mulS_run bud_st)
open Cslib.Complexity.CookLevin.Precompute (PW HW powS pow_run hornS horner_run hornVal hornT
  coeffs hornVal_coeffs tg xferS xf powB mOf TOf)
open Cslib.Complexity.CookLevin.Situation (capH)

/-- **Start counters.** The input length $n$ on $N$, every other counter empty. -/
def F0 (n : ℕ) : CK → ℕ
  | .N => n
  | _ => 0

/-- **Counters after the Horner rounds.** For parameters $P$ and $n \in \mathbb{N}$: $N = n$,
$P_n = p(n)$ and every other counter $0$. -/
noncomputable def F1 (P : Par) (n : ℕ) : CK → ℕ
  | .N => n
  | .Pn => P.p.eval n
  | _ => 0

/-- **Counters before the power loop.** For parameters $P$ and $n \in \mathbb{N}$, with
$m = n + 1 + p(n)$: $P_n = p(n)$, $M_c = m$, $N_X = n + 1$, $B = m + c$, $KC = e$, $T_c = 1$ and
every other counter $0$. -/
noncomputable def F2 (P : Par) (n : ℕ) : CK → ℕ
  | .Pn => P.p.eval n
  | .Mc => mOf P.p n
  | .NX => n + 1
  | .B => mOf P.p n + P.c
  | .KC => P.e
  | .Tc => 1
  | _ => 0

/-- **Counters after the power loop.** For parameters $P$ and $n \in \mathbb{N}$, with
$m = n + 1 + p(n)$: $P_n = p(n)$, $M_c = m$, $N_X = n + 1$, $B = m + c$, $T_c = (m + c)^e$ and
every other counter $0$. -/
noncomputable def F3 (P : Par) (n : ℕ) : CK → ℕ
  | .Pn => P.p.eval n
  | .Mc => mOf P.p n
  | .NX => n + 1
  | .B => mOf P.p n + P.c
  | .Tc => TOf P.p P.c P.e n
  | _ => 0

/-- **Time bound of the tableau.** For parameters $P$ and an input length $n$,
$T = (m + c)^e$ where $m = n + 1 + p(n)$. -/
noncomputable abbrev Par.T (P : Par) (n : ℕ) : ℕ := TOf P.p P.c P.e n

/-- **Stack cap of the tableau.** For parameters $P$ and an input length $n$,
$H = m + (T + 1) d + 1$ where $m = n + 1 + p(n)$ and $T$ is the time bound `P.T n`. -/
noncomputable abbrev Par.H (P : Par) (n : ℕ) : ℕ := capH (mOf P.p n) (P.T n) P.d

/-- **Counters at the end of the precomputation.** For parameters $P$ with layout of
label/state block size $A$, $K$ stacks and $g$ symbol codes, and $n \in \mathbb{N}$, with
$m = n + 1 + p(n)$, $T$ = `P.T n`, $H$ = `P.H n` and $W = A + K H g$: $P_n = p(n)$, $M_c = m$,
$N_X = n + 1$, $B = m + c$, $T_c = T + 1$, $D_d = d$, $H_s = H$, $G_c = g$, $HG = H g$,
$W_c = W$, $K_c = K$, $KH = K H$, $V_c = (T + 1) W$, $K_0 = k_0$, $Y = k_0 H + n + 1$,
$ZB = A + (k_0 H + n + 1) g$ and every other counter $0$. -/
noncomputable def preF (P : Par) (n : ℕ) : CK → ℕ
  | .Pn => P.p.eval n
  | .Mc => mOf P.p n
  | .NX => n + 1
  | .B => mOf P.p n + P.c
  | .Tc => P.T n + 1
  | .Dd => P.d
  | .Hs => P.H n
  | .Gc => P.L.g
  | .HG => P.H n * P.L.g
  | .Wc => P.L.rowW (P.H n)
  | .Kc => P.L.KK
  | .KH => P.L.KK * P.H n
  | .Vc => P.L.numVars (P.T n) (P.H n)
  | .K0 => P.k0
  | .Y => P.k0 * P.H n + (n + 1)
  | .ZB => P.L.A + (P.k0 * P.H n + (n + 1)) * P.L.g
  | _ => 0

/-- **Step budget of the precomputation.** For parameters $P$ and $n \in \mathbb{N}$, with $m$,
$T$, $H$, $W$, $K$, $g$ as in `preF` and $Y = k_0 H + n + 1$, the sum of the step budgets of the
precomputation stages in program order:
$1 + \mathrm{hornT}(\mathrm{coeffs}(p), n, 0) + (2 p(n) + 2) + (n + 1) + 2 + (2 m + 2) + 3
+ \mathrm{powB}(e, 1, m + c) + 1 + (d (2 T + 3) + d + 2) + 1 + (2 m + 2) + 1
+ (H (2 g + 3) + H + 2) + 2 + (K (2 H g + 3) + K + 2) + (K (2 H + 3) + K + 2) + 1
+ ((T + 1)(2 W + 3) + T + 3) + 1 + (k_0 (2 H + 3) + k_0 + 2) + (2 (n + 1) + 2) + 1
+ (Y (2 g + 3) + Y + 2)$. -/
noncomputable def preB (P : Par) (n : ℕ) : ℕ :=
  1 + hornT (coeffs P.p) n 0 + (2 * P.p.eval n + 2) + (n + 1) + 1 + 1 + (2 * mOf P.p n + 2) +
    1 + 1 + 1 + powB P.e 1 (mOf P.p n + P.c) + 1 + (P.d * (2 * P.T n + 3) + P.d + 2) + 1 +
    (2 * mOf P.p n + 2) + 1 + (P.H n * (2 * P.L.g + 3) + P.H n + 2) + 1 + 1 +
    (P.L.KK * (2 * (P.H n * P.L.g) + 3) + P.L.KK + 2) + (P.L.KK * (2 * P.H n + 3) + P.L.KK + 2) +
    1 + ((P.T n + 1) * (2 * P.L.rowW (P.H n) + 3) + (P.T n + 1) + 2) + 1 +
    (P.k0 * (2 * P.H n + 3) + P.k0 + 2) + (2 * (n + 1) + 2) + 1 +
    ((P.k0 * P.H n + (n + 1)) * (2 * P.L.g + 3) + (P.k0 * P.H n + (n + 1)) + 2)

section Pre

variable {P : Par}

theorem pre_run (n : ℕ) (o : List Bool) :
    RunLe (prog P) (preB P n) ⟨some (.pre .p1), false, st (F0 n) o⟩
      ⟨some .chd, false, st (preF P n) o⟩ := by
  refine Bud.start ?_
  refine (emitS (M := prog P) (self := .pre .p1) (x := .Pn) rfl _ _ _).bud ?_
  obtain ⟨vh, rh⟩ := horner_run (M := prog P) (b := .N) (acc := .Pn) (q := .Q) (ad := .AD)
    (t := .TMP) (coeffs P.p) (mk := GL.hlab) (exit := .pre .x1a)
    (fun i hi q => by
      rw [show (GL.hlab i q : Lab P) = .hr ⟨i, hi⟩ q from dite_eq_left hi]; rfl)
    (by decide) (coeffs P.p).length 0 (by omega)
    (update (F0 n) .Pn (0 + F0 n .Pn)) (by simp [F0]) (by simp [F0]) (by simp [F0]) false o
  rw [List.drop_zero] at rh
  refine rh.bud ?_
  refine bud_st (F' := F1 P n) (by
    funext z; cases z <;> simp [F0, F1, hornVal_coeffs]) ?_
  refine (copyS (M := prog P) (l₁ := .pre .x1a) (l₂ := .pre .x1b) (next := .pre .x2)
    (a := .Pn) (c := .Mc) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) _
    (by simp [F1]) _ _).bud ?_
  refine (xferS (M := prog P) (self := .pre .x2) (next := .pre .x3) rfl (by decide) (by decide)
    _ _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x3) (next := .pre .x4) (x := .Mc) rfl _ _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x4) (next := .pre .x5a) (x := .NX) rfl _ _
    _).bud ?_
  refine (copyS (M := prog P) (l₁ := .pre .x5a) (l₂ := .pre .x5b) (next := .pre .x6)
    (a := .Mc) (c := .B) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) _
    (by simp [F1, xf]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x6) (next := .pre .x7) (x := .B) rfl _ _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x7) (next := .pre .x8) (x := .KC) rfl _ _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x8) (next := .pw .hd) (x := .Tc) rfl _ _ _).bud ?_
  refine bud_st (F' := F2 P n) (by
    funext z; cases z <;> simp [F1, F2, xf, mOf] <;> omega) ?_
  refine (pow_run (M := prog P) (mk := GL.pw) (exit := .pre .x9) (fun _ => rfl) (by decide) P.e
    _ (by simp [F2]) (by simp [F2]) (by simp [F2]) (by simp [F2]) _ _).bud ?_
  refine bud_st (F' := F3 P n) (by
    funext z; cases z <;> simp [F2, F3, TOf]) ?_
  refine (emitS (M := prog P) (self := .pre .x9) (next := .mul .ml .head) (x := .Dd) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .ml) (next := .pre .x10) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .x10) (next := .pre .x11a) (x := .Hs) rfl _ _
    _).bud ?_
  refine (copyS (M := prog P) (l₁ := .pre .x11a) (l₂ := .pre .x11b) (next := .pre .g1)
    (a := .Mc) (c := .Hs) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) _
    (by simp [F3]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .g1) (next := .mul .hg .head) (x := .Gc) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .hg) (next := .pre .g2) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .g2) (next := .pre .g3) (x := .Wc) rfl _ _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .g3) (next := .mul .w .head) (x := .Kc) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .w) (next := .mul .kh .head) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .kh) (next := .pre .g4) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (incS (M := prog P) (self := .pre .g4) (next := .mul .v .head) (x := .Tc) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .v) (next := .pre .g5) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .g5) (next := .mul .y .head) (x := .K0) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .y) (next := .pre .y2a) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine (copyS (M := prog P) (l₁ := .pre .y2a) (l₂ := .pre .y2b) (next := .pre .g6)
    (a := .NX) (c := .Y) (t := .TMP) rfl rfl (by decide) (by decide) (by decide) _
    (by simp [F3]) _ _).bud ?_
  refine (emitS (M := prog P) (self := .pre .g6) (next := .mul .zb .head) (x := .ZB) rfl _ _
    _).bud ?_
  refine (mulS_run (M := prog P) (mk := GL.mul .zb) (next := .chd) (fun _ => rfl)
    (by decide) _ (by simp [F3]) (by simp [F3]) _ _).bud ?_
  refine bud_st (F' := preF P n) (by
    funext z; cases z <;>
      simp only [F3, preF, Layout.numVars, Layout.rowW, Par.H, Par.T, capH, Nat.add_eq_zero_iff,
        add_zero, and_false, mul_eq_mul_left_iff, mul_eq_mul_right_iff, ne_eq, not_false_eq_true,
        one_ne_zero, or_false, reduceCtorEq, update_idem, update_of_ne, update_self] <;>
      first | ring1 | (left; ring1)) (Bud.fin ?_ rfl)
  simp [F0, F1, F2, F3, preB, xf, capH, Par.H, Par.T, Layout.rowW, mOf]
  ring_nf
  omega

end Pre

end Cslib.Complexity.CountingCookLevin.Gen
