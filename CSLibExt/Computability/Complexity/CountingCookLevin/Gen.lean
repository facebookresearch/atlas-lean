/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.CountingCookLevin.Extra
public import CSLibExt.Computability.Complexity.CookLevin.Precompute

/-!
# Counting Cook–Levin: the generator of the uniqueness clauses

A counter machine (in the counter view of `CookLevin.CounterView`) that, started with the input
length $n$ on one counter, computes the tableau bounds of the Cook–Levin reduction and emits the
dense encoding of the uniqueness clauses `extra`.

* `CK`: the counters; `CL`: the clause kinds (pair clauses of the three kinds of blocks, the
  situation units of row `0`, the certificate unit); `GL`: the labels; `prog`: the program.
* `lit_run`, `pair_run`, `unit_run`, `skip_run`: one literal and one clause.
* `chain_run`, `chain_start`: a descending chain of clause labels.
* `lab_chain`, `sit_chain`, `cel_chain`, `su_chain`: the four clause chains.
-/

@[expose] public section

namespace Cslib.Complexity.CountingCookLevin.Gen

open MetaMathlibExt MetaMathlibExt.TM2Program Cslib.Complexity.DenseSAT Turing Function
open Cslib.Complexity.CookLevin
open Cslib.Complexity.CookLevin.Family (Layout gapEnc Inc encodeClause_denseClause denseClause)
open Cslib.Complexity.CookLevin.CounterView (MS SK SΓ st st_c st_out emitS emitOut incS drainS
  xferES copyS mulS mulS_run gapS bud_st stLoop)
open Cslib.Complexity.CookLevin.Precompute (PW HW powS pow_run hornS horner_run hornVal hornT
  coeffs hornVal_coeffs tg xferS xf powB mOf TOf)

/-! ## Counters, clause kinds and labels -/

-- Counters of the uniqueness-clause generator. Thirty-one unit counters: those of the
-- precomputation ($N$, $P_n$, $Q$, $AD$, $TMP$, $KC$, $M_c$, $B$, $T_c$, $D_d$, $H_s$, $N_X$), the
-- layout constants ($G_c$, $HG$, $W_c$, $K_c$, $KH$, $V_c$), the loop and base counters ($RB$,
-- $T_d$, $CB$, $BD$, $ZR$, $ZB$, $Y$, $K_0$, $CU$, $PD$) and the scratch counters of the literal
-- routine ($P$, $c_1$, $c_2$).
inductive CK
  | N | Pn | Q | AD | TMP | KC | Mc | B | Tc | Dd | Hs | NX | Gc | HG | Wc | Kc | KH | Vc
  | RB | Td | CB | BD | ZR | ZB | Y | K0 | CU | PD | P | c1 | c2
  deriving DecidableEq

instance CK.instFintypeEnumFix : Fintype CK where
  elems := ⟨↑[CK.N, CK.Pn, CK.Q, CK.AD, CK.TMP, CK.KC, CK.Mc, CK.B, CK.Tc, CK.Dd, CK.Hs, CK.NX,
      CK.Gc, CK.HG, CK.Wc, CK.Kc, CK.KH, CK.Vc, CK.RB, CK.Td, CK.CB, CK.BD, CK.ZR, CK.ZB, CK.Y,
      CK.K0, CK.CU, CK.PD, CK.P, CK.c1, CK.c2], by decide⟩
  complete := fun x => by cases x <;> decide

-- Clause kinds of the uniqueness-clause generator. For $A_0, N, g \in \mathbb{N}$, a clause kind is
-- a pair index $i < A_0^2$ of the (label, state) block, a pair index $i < N^2$ of the situation
-- block, a pair index $i < g^2$ of a cell block, a situation unit $i < N$ of row $0$, or the
-- certificate unit.
inductive CL (A0 N g : ℕ)
  | lab (i : Fin (A0 * A0))
  | sit (i : Fin (N * N))
  | cel (i : Fin (g * g))
  | su (i : Fin N)
  | cu
  deriving DecidableEq, Fintype

namespace CL

variable {A0 N g : ℕ}

-- Base counter of a clause kind. The counter holding the start of the block of the clause: $RB$ for
-- the (label, state) and situation blocks, $CB$ for cell blocks, $ZR$ for the situation units and
-- $CU$ for the certificate unit.
def bc : CL A0 N g → CK
  | lab _ => .RB
  | sit _ => .RB
  | cel _ => .CB
  | su _ => .ZR
  | cu => .CU

-- Pair clause kinds. `true` on the pair indices of the three block kinds (`lab`, `sit`, `cel`) and
-- `false` on the situation units and the certificate unit.
def two : CL A0 N g → Bool
  | su _ => false
  | cu => false
  | _ => true

-- Offset of the upper literal. For a pair index $i$ of a block of size $z$, the offset $i \bmod z$
-- (plus $A_0$ for the situation block); for a situation unit $i$, the offset $A_0 + i$; for the
-- certificate unit, $0$.
def hi : CL A0 N g → ℕ
  | lab i => i.1 % A0
  | sit i => A0 + i.1 % N
  | cel i => i.1 % g
  | su i => A0 + i.1
  | cu => 0

-- Offset of the lower literal. For a pair index $i$ of a block of size $z$, the offset $\lfloor i /
-- z \rfloor$ (plus $A_0$ for the situation block); $0$ for the unit kinds.
def lo : CL A0 N g → ℕ
  | lab i => i.1 / A0
  | sit i => A0 + i.1 / N
  | cel i => i.1 / g
  | _ => 0

-- Emitted clause kinds. On a pair index $i$ of a block of size $z$ ($z = A_0$, $N$ or $g$ for
-- `lab`, `sit` or `cel`), `true` exactly when $\lfloor i / z \rfloor < i \bmod z$; `true` on the
-- situation units and the certificate unit.
def ok : CL A0 N g → Bool
  | lab i => decide (i.1 / A0 < i.1 % A0)
  | sit i => decide (i.1 / N < i.1 % N)
  | cel i => decide (i.1 / g < i.1 % g)
  | _ => true

-- Offset of a literal. The upper offset for `true`, the lower offset for `false`.
def off (c : CL A0 N g) (w : Bool) : ℕ := if w then c.hi else c.lo

theorem bc_ne (c : CL A0 N g) : c.bc ≠ .Q ∧ c.bc ≠ .TMP ∧ c.bc ≠ .P := by
  cases c <;> simp [bc]

theorem bc_ne' (c : CL A0 N g) : c.bc ≠ .Vc := by
  cases c <;> simp [bc]

end CL

-- Stages of the literal routine. The stages of `litP`: `cp1` and `cp2` (copy the base counter onto
-- $Q$), `eo` (add the offset), `dec`, `cmp`, `r o`, `rB o` and `emL` for $o \in \{<, =, >\}$
-- (compare $P$ with $Q$ and emit the gap), `bad` (halt), `slot` (emit the negative slot) and `dq`
-- (clear $Q$).
inductive LS
  | cp1 | cp2 | eo | dec | cmp | r (o : Ordering) | rB (o : Ordering) | emL | bad | slot | dq
  deriving DecidableEq, Fintype

-- Multiplication sites of the generator. The ten places where `prog` runs the multiplication
-- routine `mulS`, which adds a product $a \cdot b$ of counters to a counter $c$: `ml` ($D_d \cdot
-- T_c$ to $H_s$), `hg` ($H_s \cdot G_c$ to $HG$), `w` ($K_c \cdot HG$ to $W_c$), `kh` ($K_c \cdot
-- H_s$ to $KH$), `v` ($T_c \cdot W_c$ to $V_c$), `y` ($K_0 \cdot H_s$ to $Y$), `zb` ($Y \cdot G_c$
-- to $ZB$), `cm` ($P_n \cdot G_c$ to $CU$), `rm` ($T_c \cdot W_c$ to $RB$) and `bm` ($KH \cdot G_c$
-- to $CB$).
inductive MSite
  | ml | hg | w | kh | v | y | zb | cm | rm | bm
  deriving DecidableEq

instance MSite.instFintypeEnumFix : Fintype MSite where
  elems := ⟨↑[MSite.ml, MSite.hg, MSite.w, MSite.kh, MSite.v, MSite.y, MSite.zb, MSite.cm,
      MSite.rm, MSite.bm], by decide⟩
  complete := fun x => by cases x <;> decide

-- Plain precomputation stages of the generator. The twenty-three labels `p1`, `x1a`, …, `x11b`,
-- `g1`, …, `g6`, `y2a`, `y2b` of the single-instruction stages of the precomputation of `prog`
-- (those that are not Horner, power-loop or multiplication stages).
inductive PL
  | p1 | x1a | x1b | x2 | x3 | x4 | x5a | x5b | x6 | x7 | x8 | x9 | x10 | x11a | x11b
  | g1 | g2 | g3 | g4 | g5 | y2a | y2b | g6
  deriving DecidableEq

instance PL.instFintypeEnumFix : Fintype PL where
  elems := ⟨↑[PL.p1, PL.x1a, PL.x1b, PL.x2, PL.x3, PL.x4, PL.x5a, PL.x5b, PL.x6, PL.x7, PL.x8,
      PL.x9, PL.x10, PL.x11a, PL.x11b, PL.g1, PL.g2, PL.g3, PL.g4, PL.g5, PL.y2a, PL.y2b,
      PL.g6], by decide⟩
  complete := fun x => by cases x <;> decide

-- Labels of the uniqueness-clause generator. For $D$ Horner rounds and clause kinds for $A_0$, $N$,
-- $g$: Horner stages, plain precomputation stages, power-loop stages, multiplication stages, the
-- labels of the certificate loop (`chd`, `crest`, `cb1`, `cb2`, `cdr`), of the row loop (`rhd`,
-- `rrest`, `rdr`) and of the cell loop inside it (`bhd`, `brest`, `bc1`, `bc2`, `bA`, `bdr`), the
-- labels of each clause kind (`e00`, `cv1`, `cv2`, `lit`, `fin`), and `done`.
inductive GL (D A0 N g : ℕ)
  | hr (i : Fin D) (s : HW)
  | pre (s : PL)
  | pw (s : PW)
  | mul (m : MSite) (s : MS)
  | chd | crest | cb1 | cb2 | cdr
  | rhd | rrest | bhd | brest | bc1 | bc2 | bA | bdr | rdr
  | e00 (c : CL A0 N g)
  | cv1 (c : CL A0 N g)
  | cv2 (c : CL A0 N g)
  | lit (c : CL A0 N g) (w : Bool) (s : LS)
  | fin (c : CL A0 N g)
  | done
  deriving DecidableEq, Fintype

namespace GL

variable {D A0 N g : ℕ}

-- Horner labels indexed by naturals. Stage $s$ of round $i$ if $i < D$, else `x1a`.
def hlab (i : ℕ) (s : HW) : GL D A0 N g := if h : i < D then .hr ⟨i, h⟩ s else .pre .x1a

-- Entry of a (label, state) pair. `e00 (lab i)` if $i < A_0^2$, else `rdr`.
def labFrom (i : ℕ) : GL D A0 N g := if h : i < A0 * A0 then .e00 (.lab ⟨i, h⟩) else .rdr

-- Start of the (label, state) chain. `rdr` if $A_0^2 = 0$, else `labFrom` $(A_0^2 - 1)$.
def labStart : GL D A0 N g := if A0 * A0 = 0 then .rdr else labFrom (A0 * A0 - 1)

-- Entry of a situation pair. `e00 (sit i)` if $i < N^2$, else `labStart`.
def sitFrom (i : ℕ) : GL D A0 N g := if h : i < N * N then .e00 (.sit ⟨i, h⟩) else labStart

-- Start of the situation chain. `labStart` if $N^2 = 0$, else `sitFrom` $(N^2 - 1)$.
def sitStart : GL D A0 N g := if N * N = 0 then labStart else sitFrom (N * N - 1)

-- Entry of a cell pair. `e00 (cel i)` if $i < g^2$, else `bdr`.
def celFrom (i : ℕ) : GL D A0 N g := if h : i < g * g then .e00 (.cel ⟨i, h⟩) else .bdr

-- Start of the cell chain. `bdr` if $g^2 = 0$, else `celFrom` $(g^2 - 1)$.
def celStart : GL D A0 N g := if g * g = 0 then .bdr else celFrom (g * g - 1)

-- Entry of a situation unit. `e00 (su i)` if $i < N$, else `rhd`.
def suFrom (i : ℕ) : GL D A0 N g := if h : i < N then .e00 (.su ⟨i, h⟩) else .rhd

-- Start of the situation-unit chain. `rhd` if $N = 0$, else `suFrom` $(N - 1)$.
def suStart : GL D A0 N g := if N = 0 then .rhd else suFrom (N - 1)

-- Label after a clause. For a pair or unit kind of index $i > 0$, the entry label of index $i - 1$
-- of the same kind (`labFrom`, `sitFrom`, `celFrom`, `suFrom`); for index $0$, `rdr`, `labStart`,
-- `bdr` or `rhd` for `lab`, `sit`, `cel` or `su`; for the certificate unit, `cdr`.
def nextC : CL A0 N g → GL D A0 N g
  | .lab i => if i.1 = 0 then .rdr else labFrom (i.1 - 1)
  | .sit i => if i.1 = 0 then labStart else sitFrom (i.1 - 1)
  | .cel i => if i.1 = 0 then .bdr else celFrom (i.1 - 1)
  | .su i => if i.1 = 0 then .rhd else suFrom (i.1 - 1)
  | .cu => .cdr

-- Label after a literal. `lit c false cp1` if $w$ is `true` and $c$ is a pair kind, and `fin c`
-- otherwise.
def afterLit (c : CL A0 N g) (w : Bool) : GL D A0 N g :=
  if w && c.two then .lit c false .cp1 else .fin c

end GL

/-- **Parameters of the generator.** A layout $L$, the number $A_0$ of (label, state) codes, the
index $k_0$ of the input stack, the certificate-length polynomial $p$ and the constants $c$, $e$,
$d$ of the time bound $T = (m + c)^e$ and of the stack cap $H = m + (T + 1) d + 1$. -/
structure Par where
  /-- **Layout.** The tableau layout. -/
  L : Layout
  /-- **Number of codes.** The number $A_0$ of (label, state) codes. -/
  A0 : ℕ
  /-- **Input stack.** The index $k_0$ of the input stack. -/
  k0 : ℕ
  /-- **Certificate length.** The certificate-length polynomial $p$. -/
  p : Polynomial ℕ
  /-- **Time offset.** The offset $c$ of the time bound $(m + c)^e$. -/
  c : ℕ
  /-- **Time exponent.** The exponent $e$ of the time bound $(m + c)^e$. -/
  e : ℕ
  /-- **Window depth.** The window depth $d$. -/
  d : ℕ

-- Number of Horner rounds. The length of the coefficient list `coeffs` of $p$.
noncomputable abbrev Par.D (P : Par) : ℕ := (coeffs P.p).length

-- Number of situation variables per row. $A - A_0$, for the label/state block size $A$ of the
-- layout.
abbrev Par.N (P : Par) : ℕ := P.L.A - P.A0

-- Labels of the generator for parameters $P$. `GL D A₀ N g` for the number $D$ of Horner rounds,
-- $A_0$, $N = A - A_0$ and the number $g$ of symbol codes of $P$.
abbrev Lab (P : Par) := GL P.D P.A0 P.N P.L.g

-- Clause kinds of the generator for parameters $P$. `CL A₀ N g` for $A_0$, $N = A - A_0$ and the
-- number $g$ of symbol codes of $P$.
abbrev Cls (P : Par) := CL P.A0 P.N P.L.g

/-! ## The program -/

section Prog

variable (P : Par)

-- Literal routine. For a clause kind $c$ and a literal choice $w$, the routine copies the base
-- counter of $c$ onto $Q$, adds the offset of the literal, emits the empty slots between the
-- current position $P$ and $Q$ (setting $P$ to $Q$), emits a negative slot, clears $Q$ and goes to
-- the label after the literal.
noncomputable def litP (c : Cls P) (w : Bool) : LS → TM2.Stmt (SΓ CK) (Lab P) Bool
  | .cp1 => xfer (.c c.bc) [⟨.c .Q, ()⟩, ⟨.c .TMP, ()⟩] (.lit c w .cp1) (.lit c w .cp2)
  | .cp2 => xfer (.c .TMP) [⟨.c c.bc, ()⟩] (.lit c w .cp2) (.lit c w .eo)
  | .eo => emitR (.c .Q) (List.replicate (c.off w) ()) (.lit c w .dec)
  | .dec => decr (.c .P) (.lit c w .bad) (.lit c w .cmp)
  | .cmp => cmpStep (.c .P) (.c .Q) (.c .c1) (.c .c2) () () (.lit c w .cmp)
      (.lit c w (.r .lt)) (.lit c w (.r .eq)) (.lit c w (.r .gt))
  | .r o => xfer (.c .c1) [⟨.c .P, ()⟩] (.lit c w (.r o)) (.lit c w (.rB o))
  | .rB o => xfer (.c .c2) [⟨.c .Q, ()⟩] (.lit c w (.rB o))
      (if o = .eq then .lit c w .slot else .lit c w .emL)
  | .emL => emitR .out [false, true] (.lit c w .dec)
  | .bad => .halt
  | .slot => emitR .out (encodeSlot (some false)) (.lit c w .dq)
  | .dq => xfer (.c .Q) [] (.lit c w .dq) (GL.afterLit c w)

-- The uniqueness-clause generator. Started with the input length $n$ on counter $N$, it evaluates
-- $p(n)$ by Horner's rule, computes $m = n + 1 + p(n)$, $T = (m + c)^e$, $H = m + (T + 1) d + 1$,
-- the row width $W$, the number of variables $V = (T + 1) W$ and the base of the certificate cells,
-- and then emits, last clause first, the certificate units, the situation units of row $0$ and, for
-- each row, its pair clauses.
noncomputable def prog : Lab P → TM2.Stmt (SΓ CK) (Lab P) Bool
  | .hr i s => hornS .N .Pn .Q .AD .TMP (coeffs P.p)[i] (GL.hlab i.1)
      (if i.1 + 1 < P.D then GL.hlab (i.1 + 1) (.mul .head) else .pre .x1a) s
  | .pre .p1 => emitR (.c .Pn) (List.replicate 0 ())
      (if 0 < P.D then GL.hlab 0 (.mul .head) else .pre .x1a)
  | .pre .x1a => xfer (.c .Pn) [⟨.c .Mc, ()⟩, ⟨.c .TMP, ()⟩] (.pre .x1a) (.pre .x1b)
  | .pre .x1b => xfer (.c .TMP) [⟨.c .Pn, ()⟩] (.pre .x1b) (.pre .x2)
  | .pre .x2 => xfer (.c .N) (tg [.Mc, .NX]) (.pre .x2) (.pre .x3)
  | .pre .x3 => emitR (.c .Mc) (List.replicate 1 ()) (.pre .x4)
  | .pre .x4 => emitR (.c .NX) (List.replicate 1 ()) (.pre .x5a)
  | .pre .x5a => xfer (.c .Mc) [⟨.c .B, ()⟩, ⟨.c .TMP, ()⟩] (.pre .x5a) (.pre .x5b)
  | .pre .x5b => xfer (.c .TMP) [⟨.c .Mc, ()⟩] (.pre .x5b) (.pre .x6)
  | .pre .x6 => emitR (.c .B) (List.replicate P.c ()) (.pre .x7)
  | .pre .x7 => emitR (.c .KC) (List.replicate P.e ()) (.pre .x8)
  | .pre .x8 => emitR (.c .Tc) (List.replicate 1 ()) (.pw .hd)
  | .pw s => powS .B .KC .Tc .Q .AD .TMP GL.pw (.pre .x9) s
  | .pre .x9 => emitR (.c .Dd) (List.replicate P.d ()) (.mul .ml .head)
  | .mul .ml s => mulS .Dd .AD .Tc .Hs .TMP (GL.mul .ml) (.pre .x10) s
  | .pre .x10 => emitR (.c .Hs) (List.replicate (P.d + 1) ()) (.pre .x11a)
  | .pre .x11a => xfer (.c .Mc) [⟨.c .Hs, ()⟩, ⟨.c .TMP, ()⟩] (.pre .x11a) (.pre .x11b)
  | .pre .x11b => xfer (.c .TMP) [⟨.c .Mc, ()⟩] (.pre .x11b) (.pre .g1)
  | .pre .g1 => emitR (.c .Gc) (List.replicate P.L.g ()) (.mul .hg .head)
  | .mul .hg s => mulS .Hs .AD .Gc .HG .TMP (GL.mul .hg) (.pre .g2) s
  | .pre .g2 => emitR (.c .Wc) (List.replicate P.L.A ()) (.pre .g3)
  | .pre .g3 => emitR (.c .Kc) (List.replicate P.L.KK ()) (.mul .w .head)
  | .mul .w s => mulS .Kc .AD .HG .Wc .TMP (GL.mul .w) (.mul .kh .head) s
  | .mul .kh s => mulS .Kc .AD .Hs .KH .TMP (GL.mul .kh) (.pre .g4) s
  | .pre .g4 => incr (.c .Tc) () (.mul .v .head)
  | .mul .v s => mulS .Tc .AD .Wc .Vc .TMP (GL.mul .v) (.pre .g5) s
  | .pre .g5 => emitR (.c .K0) (List.replicate P.k0 ()) (.mul .y .head)
  | .mul .y s => mulS .K0 .AD .Hs .Y .TMP (GL.mul .y) (.pre .y2a) s
  | .pre .y2a => xfer (.c .NX) [⟨.c .Y, ()⟩, ⟨.c .TMP, ()⟩] (.pre .y2a) (.pre .y2b)
  | .pre .y2b => xfer (.c .TMP) [⟨.c .NX, ()⟩] (.pre .y2b) (.pre .g6)
  | .pre .g6 => emitR (.c .ZB) (List.replicate P.L.A ()) (.mul .zb .head)
  | .mul .zb s => mulS .Y .AD .Gc .ZB .TMP (GL.mul .zb) .chd s
  | .chd => forHead (.c .Pn) (.c .PD) () .cb1 .crest
  | .crest => xfer (.c .PD) [⟨.c .Pn, ()⟩] .crest GL.suStart
  | .cb1 => xfer (.c .ZB) [⟨.c .CU, ()⟩, ⟨.c .TMP, ()⟩] .cb1 .cb2
  | .cb2 => xfer (.c .TMP) [⟨.c .ZB, ()⟩] .cb2 (.mul .cm .head)
  | .mul .cm s => mulS .Pn .AD .Gc .CU .TMP (GL.mul .cm) (.e00 .cu) s
  | .cdr => xfer (.c .CU) [] .cdr .chd
  | .rhd => forHead (.c .Tc) (.c .Td) () (.mul .rm .head) .rrest
  | .rrest => xfer (.c .Td) [⟨.c .Tc, ()⟩] .rrest .done
  | .mul .rm s => mulS .Tc .AD .Wc .RB .TMP (GL.mul .rm) .bhd s
  | .bhd => forHead (.c .KH) (.c .BD) () .bc1 .brest
  | .brest => xfer (.c .BD) [⟨.c .KH, ()⟩] .brest GL.sitStart
  | .bc1 => xfer (.c .RB) [⟨.c .CB, ()⟩, ⟨.c .TMP, ()⟩] .bc1 .bc2
  | .bc2 => xfer (.c .TMP) [⟨.c .RB, ()⟩] .bc2 .bA
  | .bA => emitR (.c .CB) (List.replicate P.L.A ()) (.mul .bm .head)
  | .mul .bm s => mulS .KH .AD .Gc .CB .TMP (GL.mul .bm) GL.celStart s
  | .bdr => xfer (.c .CB) [] .bdr .bhd
  | .rdr => xfer (.c .RB) [] .rdr .rhd
  | .e00 c => if c.ok then emitR .out [false, false] (.cv1 c)
      else .load (fun _ => false) (.goto fun _ => GL.nextC c)
  | .cv1 c => xfer (.c .Vc) [⟨.c .P, ()⟩, ⟨.c .TMP, ()⟩] (.cv1 c) (.cv2 c)
  | .cv2 c => xfer (.c .TMP) [⟨.c .Vc, ()⟩] (.cv2 c) (.lit c true .cp1)
  | .lit c w s => litP P c w s
  | .fin c => xferE (.c .P) .out [false, true] (.fin c) (GL.nextC c)
  | .done => .halt

end Prog

/-! ## One literal and one clause -/

-- Empty scratch counters. The counters $Q$, $AD$, $TMP$, $c_1$, $c_2$ and $P$ are $0$.
structure Rest (F : CK → ℕ) : Prop where
  Q : F .Q = 0
  AD : F .AD = 0
  tmp : F .TMP = 0
  c1 : F .c1 = 0
  c2 : F .c2 = 0
  P : F .P = 0

section Clause

variable {P : Par}

theorem lit_run (c : Cls P) (w : Bool) (F : CK → ℕ) (hQ : F .Q = 0) (htmp : F .TMP = 0)
    (hc1 : F .c1 = 0) (hc2 : F .c2 = 0) (q gap : ℕ)
    (hq : q = F c.bc + c.off w) (hp : F .P = q + gap + 1) (o : List Bool) (v : Bool) :
    RunLe (prog P) (gap * (3 * q + 6) + 2 * F c.bc + 4 * q + 9)
      ⟨some (.lit c w .cp1), v, st F o⟩
      ⟨some (GL.afterLit c w), false,
        st (update F .P q) (encodeSlot (some false) ++ rep [false, true] gap ++ o)⟩ := by
  obtain ⟨b1, b2, b3⟩ := c.bc_ne
  refine Bud.start ?_
  refine (copyS (M := prog P) (l₁ := .lit c w .cp1) (l₂ := .lit c w .cp2)
    (next := .lit c w .eo) rfl rfl b1 b2 (by decide) F htmp v o).bud ?_
  refine (emitS (M := prog P) (self := .lit c w .eo) (next := .lit c w .dec) rfl _ _
    _).bud ?_
  refine (gapS (M := prog P) (P := .P) (Q := .Q) (T1 := .c1) (T2 := .c2)
    (ys := [false, true])
    (dec := .lit c w .dec) (cmpL := .lit c w .cmp) (emitL := .lit c w .emL)
    (ifZero := .lit c w .bad) (next := .lit c w .slot) (r := fun o => .lit c w (.r o))
    (rB := fun o => .lit c w (.rB o))
    (out := fun o => if o = .eq then .lit c w .slot else .lit c w .emL)
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (by decide) q gap _
    (by simp [hp]) (by simp [hQ, hq]; omega) (by simp [hc1]) (by simp [hc2]) _ _).bud ?_
  refine (emitOut (M := prog P) (self := .lit c w .slot) (next := .lit c w .dq) rfl _ _
    _).bud ?_
  refine (drainS (M := prog P) (self := .lit c w .dq) (next := GL.afterLit c w) (x := .Q) rfl _
    _ _).bud ?_
  refine Bud.fin ?_ ?_
  · simp [hQ, hq]; omega
  · rw [List.append_assoc]
    congr 2
    funext x; cases x <;> simp [hQ, hq]

-- Step budget of one clause. For $V \in \mathbb{N}$, $2 V (3 V + 6) + 16 V + 25$.
def clB (V : ℕ) : ℕ := 2 * (V * (3 * V + 6)) + 16 * V + 25

theorem encodeClause_negPair {V p q : ℕ} (hpq : p < q) (hq : q < V) :
    encodeClause (negPair V p q) =
      rep [false, true] p ++ (encodeSlot (some false) ++ (rep [false, true] (q - p - 1) ++
        (encodeSlot (some false) ++ (rep [false, true] (V - q - 1) ++ [false, false])))) := by
  rw [negPair, encodeClause_denseClause
    (show Inc 0 [(p, false), (q, false)] V from ⟨Nat.zero_le _, hpq, hq⟩)]
  simp only [gapEnc, Nat.sub_zero, List.append_assoc]
  rw [show q - (p + 1) = q - p - 1 by omega, show V - (q + 1) = V - q - 1 by omega]

theorem encodeClause_negUnit {V p : ℕ} (hp : p < V) :
    encodeClause (negUnit V p) =
      rep [false, true] p ++ (encodeSlot (some false) ++
        (rep [false, true] (V - p - 1) ++ [false, false])) := by
  rw [negUnit, encodeClause_denseClause (show Inc 0 [(p, false)] V from ⟨Nat.zero_le _, hp⟩)]
  simp only [gapEnc, Nat.sub_zero, List.append_assoc]
  rw [show V - (p + 1) = V - p - 1 by omega]

theorem pair_run (c : Cls P) (hok : c.ok = true) (htwo : c.two = true) {V : ℕ} (F : CK → ℕ)
    (hF : Rest F) (hV : F .Vc = V) (hlh : c.lo < c.hi) (hlt : F c.bc + c.hi < V)
    (o : List Bool) (v : Bool) :
    RunLe (prog P) (clB V) ⟨some (.e00 c), v, st F o⟩
      ⟨some (GL.nextC c), false,
        st F (encodeClause (negPair V (F c.bc + c.lo) (F c.bc + c.hi)) ++ o)⟩ := by
  obtain ⟨b1, b2, b3⟩ := c.bc_ne
  have b4 := c.bc_ne'
  set q := F c.bc + c.hi with hqd
  set q' := F c.bc + c.lo with hq'd
  have he : prog P (.e00 c) = emitR .out [false, false] (.cv1 c) := by
    simp only [prog, hok, ite_true]
  refine Bud.start ?_
  refine (emitOut (M := prog P) (self := .e00 c) (next := .cv1 c) he _ _ _).bud ?_
  refine (copyS (M := prog P) (l₁ := .cv1 c) (l₂ := .cv2 c) (next := .lit c true .cp1)
    rfl rfl (by decide) (by decide) (by decide) F hF.tmp v _).bud ?_
  have r1 := lit_run (P := P) c true (update F .P (F .Vc + F .P)) (by simp [hF.Q])
    (by simp [hF.tmp]) (by simp [hF.c1]) (by simp [hF.c2]) q (V - q - 1)
    (by simp [hqd, CL.off, b3]) (by simp [hV, hF.P]; omega) ([false, false] ++ o) false
  have ha1 : GL.afterLit (D := P.D) c true = .lit c false .cp1 := by
    simp [GL.afterLit, htwo]
  rw [ha1] at r1
  refine r1.bud ?_
  have r2 := lit_run (P := P) c false (update (update F .P (F .Vc + F .P)) .P q)
    (by simp [hF.Q]) (by simp [hF.tmp]) (by simp [hF.c1]) (by simp [hF.c2]) q' (q - q' - 1)
    (by simp [hq'd, CL.off, b3]) (by simp; omega)
    (encodeSlot (some false) ++ rep [false, true] (V - q - 1) ++ ([false, false] ++ o)) false
  have ha2 : GL.afterLit (D := P.D) c false = .fin c := by simp [GL.afterLit]
  rw [ha2] at r2
  refine r2.bud ?_
  refine (xferES (M := prog P) (self := .fin c) (next := GL.nextC c) (x := .P) rfl _ _
    _).bud ?_
  refine Bud.fin ?_ ?_
  · simp only [update_self, ne_eq, b3, not_false_eq_true, update_of_ne, hV, hF.P]
    have h1 : (V - q - 1) * (3 * q + 6) ≤ V * (3 * V + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (q - q' - 1) * (3 * q' + 6) ≤ V * (3 * V + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold clB
    omega
  · rw [encodeClause_negPair (by omega) hlt]
    simp only [update_self, update_idem, List.append_assoc]
    congr 2
    funext x; cases x <;> simp [hF.P]

theorem unit_run (c : Cls P) (htwo : c.two = false) {V : ℕ} (F : CK → ℕ)
    (hF : Rest F) (hV : F .Vc = V) (hlt : F c.bc + c.hi < V) (o : List Bool) (v : Bool) :
    RunLe (prog P) (clB V) ⟨some (.e00 c), v, st F o⟩
      ⟨some (GL.nextC c), false, st F (encodeClause (negUnit V (F c.bc + c.hi)) ++ o)⟩ := by
  obtain ⟨b1, b2, b3⟩ := c.bc_ne
  have hok : c.ok = true := by cases c <;> simp_all [CL.two, CL.ok]
  set q := F c.bc + c.hi with hqd
  have he : prog P (.e00 c) = emitR .out [false, false] (.cv1 c) := by
    simp only [prog, hok, ite_true]
  refine Bud.start ?_
  refine (emitOut (M := prog P) (self := .e00 c) (next := .cv1 c) he _ _ _).bud ?_
  refine (copyS (M := prog P) (l₁ := .cv1 c) (l₂ := .cv2 c) (next := .lit c true .cp1)
    rfl rfl (by decide) (by decide) (by decide) F hF.tmp v _).bud ?_
  have r1 := lit_run (P := P) c true (update F .P (F .Vc + F .P)) (by simp [hF.Q])
    (by simp [hF.tmp]) (by simp [hF.c1]) (by simp [hF.c2]) q (V - q - 1)
    (by simp [hqd, CL.off, b3]) (by simp [hV, hF.P]; omega) ([false, false] ++ o) false
  have ha1 : GL.afterLit (D := P.D) c true = .fin c := by simp [GL.afterLit, htwo]
  rw [ha1] at r1
  refine r1.bud ?_
  refine (xferES (M := prog P) (self := .fin c) (next := GL.nextC c) (x := .P) rfl _ _
    _).bud ?_
  refine Bud.fin ?_ ?_
  · simp only [update_self, ne_eq, b3, not_false_eq_true, update_of_ne, hV, hF.P]
    have h1 : (V - q - 1) * (3 * q + 6) ≤ V * (3 * V + 6) :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold clB
    omega
  · rw [encodeClause_negUnit hlt]
    simp only [update_self, update_idem, List.append_assoc]
    congr 2
    funext x; cases x <;> simp [hF.P]

theorem skip_run (c : Cls P) (hok : c.ok = false) (F : CK → ℕ) (V : ℕ) (o : List Bool)
    (v : Bool) :
    RunLe (prog P) (clB V) ⟨some (.e00 c), v, st F o⟩ ⟨some (GL.nextC c), false, st F o⟩ := by
  have he : prog P (.e00 c) = .load (fun _ => false) (.goto fun _ => GL.nextC c) := by
    simp only [prog, hok]; rfl
  exact (Run.single (by rw [he]; rfl)).le (by unfold clB; omega)

end Clause

/-! ## Chains of clause labels -/

section Chain

variable {Λ : Type} {M : Λ → TM2.Stmt (SΓ CK) Λ Bool}

theorem chain_run (fr : ℕ → Λ) (X : Λ) (B : ℕ) (cl : ℕ → List Bool) (F : CK → ℕ) (Z : ℕ)
    (h : ∀ i < Z, ∀ (o : List Bool) (v : Bool), RunLe M B ⟨some (fr i), v, st F o⟩
      ⟨some (if i = 0 then X else fr (i - 1)), false, st F (cl i ++ o)⟩) :
    ∀ i < Z, ∀ (o : List Bool) (v : Bool), RunLe M ((i + 1) * B) ⟨some (fr i), v, st F o⟩
      ⟨some X, false, st F ((List.range (i + 1)).flatMap cl ++ o)⟩ := by
  intro i
  induction i with
  | zero =>
      intro hi o v
      have r := h 0 hi o v
      simpa using r
  | succ i ih =>
      intro hi o v
      have r := h (i + 1) hi o v
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at r
      refine Bud.start (r.bud ?_)
      have := ih (by omega) (cl (i + 1) ++ o) false
      rw [List.range_succ (n := i + 1), List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
      refine this.bud (Bud.fin ?_ rfl)
      rw [Nat.succ_mul (i + 1)]; omega

theorem chain_start (fr : ℕ → Λ) (X : Λ) (B : ℕ) (cl : ℕ → List Bool) (F : CK → ℕ) (Z : ℕ)
    (h : ∀ i < Z, ∀ (o : List Bool) (v : Bool), RunLe M B ⟨some (fr i), v, st F o⟩
      ⟨some (if i = 0 then X else fr (i - 1)), false, st F (cl i ++ o)⟩) (o : List Bool) :
    RunLe M (Z * B) ⟨some (if Z = 0 then X else fr (Z - 1)), false, st F o⟩
      ⟨some X, false, st F ((List.range Z).flatMap cl ++ o)⟩ := by
  by_cases hZ : Z = 0
  · subst hZ
    simp only [ite_true, List.range_zero, List.flatMap_nil, List.nil_append]
    exact RunLe.refl _ _
  · rw [ite_eq_right hZ]
    have := chain_run fr X B cl F Z h (Z - 1) (by omega) o false
    rwa [Nat.sub_add_cancel (by omega)] at this

end Chain

theorem encodeCNF_flatMap {α : Type} (l : List α) (f : α → CNF) :
    encodeCNF (l.flatMap f) = l.flatMap (fun a => encodeCNF (f a)) := by
  unfold encodeCNF
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, ih]

theorem encodeCNF_blockPairs (V b z : ℕ) :
    encodeCNF (blockPairs V b z) = (List.range (z * z)).flatMap fun i =>
      encodeCNF (if i / z < i % z then [negPair V (b + i / z) (b + i % z)] else []) :=
  encodeCNF_flatMap _ _

theorem encodeCNF_map {α : Type} (l : List α) (f : α → Clause) :
    encodeCNF (l.map f) = l.flatMap (fun a => encodeClause (f a)) := by
  unfold encodeCNF
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]

section Chains

variable {P : Par}

theorem lab_chain {V : ℕ} (F : CK → ℕ) (hF : Rest F) (hV : F .Vc = V)
    (hlt : F .RB + P.A0 ≤ V) (o : List Bool) :
    RunLe (prog P) (P.A0 * P.A0 * clB V) ⟨some GL.labStart, false, st F o⟩
      ⟨some .rdr, false, st F (encodeCNF (blockPairs V (F .RB) P.A0) ++ o)⟩ := by
  rw [encodeCNF_blockPairs]
  refine chain_start (M := prog P) GL.labFrom .rdr (clB V) _ F (P.A0 * P.A0) ?_ o
  intro i hi o v
  rw [show (GL.labFrom i : Lab P) = .e00 (.lab ⟨i, hi⟩) from dite_eq_left hi]
  change RunLe (prog P) (clB V) _ ⟨some (GL.nextC (.lab ⟨i, hi⟩)), false, _⟩
  have hz : 0 < P.A0 := by
    rcases Nat.eq_zero_or_pos P.A0 with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  have hmod : i % P.A0 < P.A0 := Nat.mod_lt _ hz
  by_cases h : i / P.A0 < i % P.A0
  · simp only [h, ite_true]
    have r := pair_run (P := P) (.lab ⟨i, hi⟩) (by simp [CL.ok, h]) rfl F hF hV
      (by simpa [CL.lo, CL.hi] using h) (by simp only [CL.bc, CL.hi]; omega) o v
    simpa [encodeCNF, CL.bc, CL.lo, CL.hi] using r
  · simp only [h, ite_false]
    have r := skip_run (P := P) (.lab ⟨i, hi⟩) (by simp [CL.ok, h]) F V o v
    simpa [encodeCNF] using r

theorem sit_chain {V : ℕ} (F : CK → ℕ) (hF : Rest F) (hV : F .Vc = V)
    (hlt : F .RB + P.A0 + P.N ≤ V) (o : List Bool) :
    RunLe (prog P) (P.N * P.N * clB V) ⟨some GL.sitStart, false, st F o⟩
      ⟨some GL.labStart, false, st F (encodeCNF (blockPairs V (F .RB + P.A0) P.N) ++ o)⟩ := by
  rw [encodeCNF_blockPairs]
  refine chain_start (M := prog P) GL.sitFrom GL.labStart (clB V) _ F (P.N * P.N) ?_ o
  intro i hi o v
  rw [show (GL.sitFrom i : Lab P) = .e00 (.sit ⟨i, hi⟩) from dite_eq_left hi]
  change RunLe (prog P) (clB V) _ ⟨some (GL.nextC (.sit ⟨i, hi⟩)), false, _⟩
  have hz : 0 < P.N := by
    rcases Nat.eq_zero_or_pos P.N with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  have hmod : i % P.N < P.N := Nat.mod_lt _ hz
  by_cases h : i / P.N < i % P.N
  · simp only [h, ite_true]
    have r := pair_run (P := P) (.sit ⟨i, hi⟩) (by simp [CL.ok, h]) rfl F hF hV
      (by simpa [CL.lo, CL.hi] using h) (by simp only [CL.bc, CL.hi]; omega) o v
    simpa [encodeCNF, CL.bc, CL.lo, CL.hi, Nat.add_assoc] using r
  · simp only [h, ite_false]
    have r := skip_run (P := P) (.sit ⟨i, hi⟩) (by simp [CL.ok, h]) F V o v
    simpa [encodeCNF] using r

theorem cel_chain {V : ℕ} (F : CK → ℕ) (hF : Rest F) (hV : F .Vc = V)
    (hlt : F .CB + P.L.g ≤ V) (o : List Bool) :
    RunLe (prog P) (P.L.g * P.L.g * clB V) ⟨some GL.celStart, false, st F o⟩
      ⟨some .bdr, false, st F (encodeCNF (blockPairs V (F .CB) P.L.g) ++ o)⟩ := by
  rw [encodeCNF_blockPairs]
  refine chain_start (M := prog P) GL.celFrom .bdr (clB V) _ F (P.L.g * P.L.g) ?_ o
  intro i hi o v
  rw [show (GL.celFrom i : Lab P) = .e00 (.cel ⟨i, hi⟩) from dite_eq_left hi]
  change RunLe (prog P) (clB V) _ ⟨some (GL.nextC (.cel ⟨i, hi⟩)), false, _⟩
  have hz : 0 < P.L.g := by
    rcases Nat.eq_zero_or_pos P.L.g with h0 | h0
    · rw [h0] at hi; simp at hi
    · exact h0
  have hmod : i % P.L.g < P.L.g := Nat.mod_lt _ hz
  by_cases h : i / P.L.g < i % P.L.g
  · simp only [h, ite_true]
    have r := pair_run (P := P) (.cel ⟨i, hi⟩) (by simp [CL.ok, h]) rfl F hF hV
      (by simpa [CL.lo, CL.hi] using h) (by simp only [CL.bc, CL.hi]; omega) o v
    simpa [encodeCNF, CL.bc, CL.lo, CL.hi] using r
  · simp only [h, ite_false]
    have r := skip_run (P := P) (.cel ⟨i, hi⟩) (by simp [CL.ok, h]) F V o v
    simpa [encodeCNF] using r

theorem su_chain {V : ℕ} (F : CK → ℕ) (hF : Rest F) (hV : F .Vc = V)
    (hlt : F .ZR + P.A0 + P.N ≤ V) (o : List Bool) :
    RunLe (prog P) (P.N * clB V) ⟨some GL.suStart, false, st F o⟩
      ⟨some .rhd, false, st F ((List.range P.N).flatMap
        (fun i => encodeClause (negUnit V (F .ZR + (P.A0 + i)))) ++ o)⟩ := by
  refine chain_start (M := prog P) GL.suFrom .rhd (clB V) _ F P.N ?_ o
  intro i hi o v
  rw [show (GL.suFrom i : Lab P) = .e00 (.su ⟨i, hi⟩) from dite_eq_left hi]
  change RunLe (prog P) (clB V) _ ⟨some (GL.nextC (.su ⟨i, hi⟩)), false, _⟩
  exact unit_run (P := P) (.su ⟨i, hi⟩) rfl F hF hV (by simp only [CL.bc, CL.hi]; omega) o v

end Chains

end Cslib.Complexity.CountingCookLevin.Gen
