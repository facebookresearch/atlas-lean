/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostHardness.Internal.Stream
public import CSLibExt.Computability.Complexity.Host
public import MathlibExt.Computability.TuringMachine.BitOps

/-!
# The token stream of the flower instance, written by a `TM2` machine

This internal module gives a multi-stack Turing machine that reads a bit string, decodes it as a
dense CNF formula and writes the token stream of the formula's flower instance, with numbers in
unary, within a polynomial number of steps. With the scans of the companion module on token
streams, this makes the flower reduction polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace SatReduction

namespace Machine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

/-! ### Stacks, alphabets and labels -/

/- The stacks: the input `X`; the formula `F` and its copy `A`; the counters `Wc` (the bound
`W`), `Rd` (rounds left), `Jc` (the vertex of the current variable), `Mc` (the number of
clauses), `Qc` (the current clause vertex), `Bc` (the first edge of the block), `Dc` (the size of
the block), `Gc`, `Rc`, `Ec` and `Fc` (the turning-cost loops) and `T` (scratch); the
accumulators `ZE` and `ZC` of the edges and the turning costs; and the output `O`. -/
private inductive K
  | X | F | A | Wc | Rd | Jc | Mc | Qc | Bc | Dc | Gc | Rc | Ec | Fc | T | ZE | ZC | O
  deriving DecidableEq

private instance : Fintype K where
  elems := ⟨↑[K.X, .F, .A, .Wc, .Rd, .Jc, .Mc, .Qc, .Bc, .Dc, .Gc, .Rc, .Ec, .Fc, .T, .ZE, .ZC,
    .O], by decide⟩
  complete := fun x => by cases x <;> decide

/- Formula tokens: the end of a clause, or a slot. -/
private inductive Tk
  | cl
  | sl (o : Option Bool)
  deriving DecidableEq

private instance : Fintype Tk where
  elems := ⟨↑[Tk.cl, .sl none, .sl (some false), .sl (some true)], by decide⟩
  complete := fun x => by
    rcases x with _ | _ | _ | _ <;> decide

/- The alphabets. -/
@[reducible] private def Γ : K → Type
  | .X | .ZE | .ZC | .O => Bool
  | .F | .A => Tk
  | _ => Unit

private instance : ∀ k, Fintype (Γ k) := fun k => by cases k <;> dsimp [Γ] <;> infer_instance

/- The state of the walk over the clauses: none before the first occurrence of the variable, and
otherwise the signs of its first and of its last occurrence so far. -/
private abbrev St := Option (Bool × Bool)

/- An emission plan: apex edges to emit, petal edges to emit, then the walk over the clauses
(`some st`) or the end of the block (`none`). -/
private abbrev Plan := Fin 3 × Fin 3 × Option St

/- The labels. -/
private inductive Lab
  | ini | rd | rd0 | rd1 | dr | mvA | s1 | s2 | s3 | rh | q1 | q2 | q3
  | wk (st : St) | cp (st : St) | fz (st : St)
  | em (pl : Plan) | eo1 (pl : Plan) | er1 (pl : Plan) | en1 (pl : Plan) | eo2 (pl : Plan)
  | er2 (pl : Plan) | en2 (pl : Plan)
  | mvB | k0 | k1 | ko | kr1 | kr2 | kp | kf1 | kf2 | kf3 | ki
  | c1o | c1r | c1n | c2o | c2r | c3o | c3r | c3n | c4o | c4r | c5o | c5r | c5n
  | kx | kx2 | kz | kz2 | kz3 | kz4
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7 | done
  deriving DecidableEq

/- The labels of the walk, the emission plans and the rest, as one finite type. -/
private def Lab.enc : Lab → Fin 64 ⊕ (Fin 3 × St) ⊕ (Fin 7 × Plan)
  | .ini => .inl 0 | .rd => .inl 1 | .rd0 => .inl 2 | .rd1 => .inl 3 | .dr => .inl 4
  | .mvA => .inl 5 | .s1 => .inl 6 | .s2 => .inl 7 | .s3 => .inl 8 | .rh => .inl 9
  | .q1 => .inl 10 | .q2 => .inl 11 | .q3 => .inl 12
  | .wk st => .inr (.inl (0, st)) | .cp st => .inr (.inl (1, st)) | .fz st => .inr (.inl (2, st))
  | .em pl => .inr (.inr (0, pl)) | .eo1 pl => .inr (.inr (1, pl))
  | .er1 pl => .inr (.inr (2, pl)) | .en1 pl => .inr (.inr (3, pl))
  | .eo2 pl => .inr (.inr (4, pl)) | .er2 pl => .inr (.inr (5, pl))
  | .en2 pl => .inr (.inr (6, pl))
  | .mvB => .inl 13 | .k0 => .inl 14 | .k1 => .inl 15 | .ko => .inl 16 | .kr1 => .inl 17
  | .kr2 => .inl 18 | .kp => .inl 19 | .kf1 => .inl 20 | .kf2 => .inl 21 | .kf3 => .inl 22
  | .ki => .inl 23 | .c1o => .inl 24 | .c1r => .inl 25 | .c1n => .inl 26 | .c2o => .inl 27
  | .c2r => .inl 28 | .c3o => .inl 29 | .c3r => .inl 30 | .c3n => .inl 31 | .c4o => .inl 32
  | .c4r => .inl 33 | .c5o => .inl 34 | .c5r => .inl 35 | .c5n => .inl 36 | .kx => .inl 37
  | .kx2 => .inl 38 | .kz => .inl 39 | .kz2 => .inl 40 | .kz3 => .inl 41 | .kz4 => .inl 42
  | .f0 => .inl 43 | .f1 => .inl 44 | .f2 => .inl 45 | .f3 => .inl 46 | .f4 => .inl 47
  | .f5 => .inl 48 | .f6 => .inl 49 | .f7 => .inl 50 | .done => .inl 51

private def Lab.dec : Fin 64 ⊕ (Fin 3 × St) ⊕ (Fin 7 × Plan) → Lab
  | .inl i => match i.val with
    | 0 => .ini | 1 => .rd | 2 => .rd0 | 3 => .rd1 | 4 => .dr | 5 => .mvA | 6 => .s1
    | 7 => .s2 | 8 => .s3 | 9 => .rh | 10 => .q1 | 11 => .q2 | 12 => .q3 | 13 => .mvB
    | 14 => .k0 | 15 => .k1 | 16 => .ko | 17 => .kr1 | 18 => .kr2 | 19 => .kp | 20 => .kf1
    | 21 => .kf2 | 22 => .kf3 | 23 => .ki | 24 => .c1o | 25 => .c1r | 26 => .c1n
    | 27 => .c2o | 28 => .c2r | 29 => .c3o | 30 => .c3r | 31 => .c3n | 32 => .c4o
    | 33 => .c4r | 34 => .c5o | 35 => .c5r | 36 => .c5n | 37 => .kx | 38 => .kx2
    | 39 => .kz | 40 => .kz2 | 41 => .kz3 | 42 => .kz4 | 43 => .f0 | 44 => .f1 | 45 => .f2
    | 46 => .f3 | 47 => .f4 | 48 => .f5 | 49 => .f6 | 50 => .f7 | _ => .done
  | .inr (.inl (i, st)) => match i.val with
    | 0 => .wk st | 1 => .cp st | _ => .fz st
  | .inr (.inr (i, pl)) => match i.val with
    | 0 => .em pl | 1 => .eo1 pl | 2 => .er1 pl | 3 => .en1 pl | 4 => .eo2 pl | 5 => .er2 pl
    | _ => .en2 pl

private theorem Lab.dec_enc (l : Lab) : Lab.dec l.enc = l := by
  cases l <;> rfl

private noncomputable instance : Fintype Lab :=
  Fintype.ofInjective Lab.enc fun a b h => by
    rw [← Lab.dec_enc a, ← Lab.dec_enc b, h]

/-! ### The machine -/

/- Draining a counter `k` onto `t` while pushing the word `w` on `o` for each unit. -/
private def outU (k t o : K) (ut : Γ t) (w : List (Γ o)) (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .pop k (fun _ o => o.isSome)
    (.branch id (.push t (fun _ => ut) (pushList o w (.goto fun _ => self)))
      (.goto fun _ => next))

/- Moving the formula from `F` to `A`, token by token. -/
private def mvTk (self next : Lab) : TM2.Stmt Γ Lab Bool :=
  .peek K.F (fun _ o => o.isNone) <| .branch id (.goto fun _ => next) <|
    .peek K.F (fun _ o => decide (o = some Tk.cl)) <| .branch id
      (.pop K.F (fun s _ => s) (.push K.A (fun _ => Tk.cl) (.goto fun _ => self))) <|
    .peek K.F (fun _ o => decide (o = some (Tk.sl none))) <| .branch id
      (.pop K.F (fun s _ => s) (.push K.A (fun _ => Tk.sl none) (.goto fun _ => self))) <|
    .peek K.F (fun _ o => decide (o = some (Tk.sl (some true)))) <| .branch id
      (.pop K.F (fun s _ => s) (.push K.A (fun _ => Tk.sl (some true))
        (.goto fun _ => self)))
      (.pop K.F (fun s _ => s) (.push K.A (fun _ => Tk.sl (some false))
        (.goto fun _ => self)))

/- Whether a token is a slot. -/
private def isSl : Option Tk → Bool
  | some (.sl _) => true
  | _ => false

/- The number of apex edges between occurrences of signs `b` and `b'`. -/
private def gapLen (b b' : Bool) : Fin 3 := if b = b' then 2 else 1

/- The plan at an occurrence of sign `b`. -/
private def occPlan : St → Bool → Plan
  | none, b => (0, 2, some (some (b, b)))
  | some (b₀, p), b => (gapLen p b, 2, some (some (b₀, b)))

/- The plan at the end of the walk. -/
private def finPlan : St → Plan
  | none => (2, 0, none)
  | some (b₀, p) => (gapLen p b₀, 0, none)

/- The plan after one more edge. -/
private def nextPlan (pl : Plan) : Plan :=
  if pl.1.val ≠ 0 then (⟨pl.1.val - 1, by omega⟩, pl.2.1, pl.2.2)
  else (0, ⟨pl.2.1.val - 1, by omega⟩, pl.2.2)

/- Where a finished plan continues. -/
private def retLab : Option St → Lab
  | none => .mvB
  | some st => .cp st

/- The program. -/
private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .ini => incr K.Wc () .rd
  | .rd => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .dr) <|
      .pop .X (fun _ o => o.getD false) <| .push .Wc (fun _ => ()) <|
        .goto fun s => if s then .rd1 else .rd0
  | .rd0 => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .dr) <|
      .pop .X (fun _ o => o.getD false) <| .push .Wc (fun _ => ()) <| .branch id
        (.push .F (fun _ => Tk.sl none) (.goto fun _ => .rd))
        (.push .F (fun _ => Tk.cl) (.push .Mc (fun _ => ()) (.goto fun _ => .rd)))
  | .rd1 => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .dr) <|
      .pop .X (fun _ o => o.getD false) <| .push .Wc (fun _ => ()) <|
        .push .F (fun s => Tk.sl (some (!s))) (.goto fun _ => .rd)
  | .dr => .peek .F (fun _ o => isSl o) <| .branch id
      (.pop .F (fun s _ => s) (.goto fun _ => .dr)) (.goto fun _ => .mvA)
  | .mvA => mvTk .mvA .s1
  | .s1 => xfer K.Wc [⟨.Rd, ()⟩, ⟨.T, ()⟩] .s1 .s2
  | .s2 => xfer K.T [⟨.Wc, ()⟩] .s2 .s3
  | .s3 => incr K.Jc () .rh
  | .rh => decr K.Rd .f0 .q1
  | .q1 => xfer K.Wc [⟨.Qc, ()⟩, ⟨.T, ()⟩] .q1 .q2
  | .q2 => xfer K.T [⟨.Wc, ()⟩] .q2 .q3
  | .q3 => incr K.Qc () (.wk none)
  | .wk st => .peek .A (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fz st) <|
      .peek .A (fun _ o => decide (o = some Tk.cl)) <| .branch id
        (.pop .A (fun s _ => s) (.push .F (fun _ => Tk.cl) (.push .Qc (fun _ => ())
          (.goto fun _ => .wk st)))) <|
      .peek .A (fun _ o => decide (o = some (Tk.sl none))) <| .branch id
        (.pop .A (fun s _ => s) (.goto fun _ => .cp st)) <|
      .peek .A (fun _ o => decide (o = some (Tk.sl (some true)))) <| .branch id
        (.pop .A (fun s _ => s) (.goto fun _ => .em (occPlan st true)))
        (.pop .A (fun s _ => s) (.goto fun _ => .em (occPlan st false)))
  | .cp st => .peek .A (fun _ o => o.isNone) <| .branch id (.goto fun _ => .wk st) <|
      .peek .A (fun _ o => decide (o = some Tk.cl)) <| .branch id
        (.pop .A (fun s _ => s) (.push .F (fun _ => Tk.cl) (.push .Qc (fun _ => ())
          (.goto fun _ => .wk st)))) <|
      .peek .A (fun _ o => decide (o = some (Tk.sl none))) <| .branch id
        (.pop .A (fun s _ => s) (.push .F (fun _ => Tk.sl none) (.goto fun _ => .cp st))) <|
      .peek .A (fun _ o => decide (o = some (Tk.sl (some true)))) <| .branch id
        (.pop .A (fun s _ => s) (.push .F (fun _ => Tk.sl (some true))
          (.goto fun _ => .cp st)))
        (.pop .A (fun s _ => s) (.push .F (fun _ => Tk.sl (some false))
          (.goto fun _ => .cp st)))
  | .fz st => .goto fun _ => .em (finPlan st)
  | .em pl => .goto fun _ => if pl.1.val = 0 ∧ pl.2.1.val = 0 then retLab pl.2.2 else .eo1 pl
  | .eo1 pl => outU .Jc .T .ZE () cU (.eo1 pl) (.er1 pl)
  | .er1 pl => xfer K.T [⟨.Jc, ()⟩] (.er1 pl) (.en1 pl)
  | .en1 pl => pushList .ZE cN (.goto fun _ => if pl.1.val ≠ 0 then .en2 pl else .eo2 pl)
  | .eo2 pl => outU .Qc .T .ZE () cU (.eo2 pl) (.er2 pl)
  | .er2 pl => xfer K.T [⟨.Qc, ()⟩] (.er2 pl) (.en2 pl)
  | .en2 pl => pushList .ZE (cN ++ cI) (.push .Dc (fun _ => ())
      (.goto fun _ => .em (nextPlan pl)))
  | .mvB => mvTk .mvB .k0
  | .k0 => xfer K.Dc [⟨.Gc, ()⟩, ⟨.T, ()⟩] .k0 .k1
  | .k1 => xfer K.T [⟨.Dc, ()⟩] .k1 .ko
  | .ko => .peek .Gc (fun _ o => o.isNone) <| .branch id (.goto fun _ => .kz)
      (.goto fun _ => .kr1)
  | .kr1 => xfer K.Gc [⟨.Rc, ()⟩, ⟨.T, ()⟩] .kr1 .kr2
  | .kr2 => xfer K.T [⟨.Gc, ()⟩] .kr2 .kp
  | .kp => .pop .Rc (fun s _ => s) <| .pop .Rc (fun s _ => s) <|
      .peek .Ec (fun _ o => o.isNone) <| .branch id
        (.pop .Rc (fun s _ => s) (.goto fun _ => .kf1)) (.goto fun _ => .kf1)
  | .kf1 => xfer K.Ec [⟨.Fc, ()⟩, ⟨.T, ()⟩] .kf1 .kf2
  | .kf2 => xfer K.T [⟨.Ec, ()⟩] .kf2 .kf3
  | .kf3 => .push .Fc (fun _ => ()) <| .push .Fc (fun _ => ()) <| .goto fun _ => .ki
  | .ki => decr K.Rc .kx .c1o
  | .c1o => outU .Jc .T .ZC () cU .c1o .c1r
  | .c1r => xfer K.T [⟨.Jc, ()⟩] .c1r .c1n
  | .c1n => emit K.ZC cN .c2o
  | .c2o => outU .Bc .T .ZC () cU .c2o .c2r
  | .c2r => xfer K.T [⟨.Bc, ()⟩] .c2r .c3o
  | .c3o => outU .Ec .T .ZC () cU .c3o .c3r
  | .c3r => xfer K.T [⟨.Ec, ()⟩] .c3r .c3n
  | .c3n => emit K.ZC cN .c4o
  | .c4o => outU .Bc .T .ZC () cU .c4o .c4r
  | .c4r => xfer K.T [⟨.Bc, ()⟩] .c4r .c5o
  | .c5o => outU .Fc .T .ZC () cU .c5o .c5r
  | .c5r => xfer K.T [⟨.Fc, ()⟩] .c5r .c5n
  | .c5n => pushList .ZC (cN ++ cI) (.push .Fc (fun _ => ()) (.goto fun _ => .ki))
  | .kx => xfer K.Fc [] .kx .kx2
  | .kx2 => .push .Ec (fun _ => ()) <| .pop .Gc (fun s _ => s) <| .goto fun _ => .ko
  | .kz => xfer K.Ec [] .kz .kz2
  | .kz2 => xfer K.Dc [⟨.Bc, ()⟩] .kz2 .kz3
  | .kz3 => xfer K.Qc [] .kz3 .kz4
  | .kz4 => incr K.Jc () .rh
  | .f0 => emit K.O cS.reverse .f1
  | .f1 => moveB K.ZC K.O some id .f1 .f2
  | .f2 => emit K.O cS.reverse .f3
  | .f3 => moveB K.ZE K.O some id .f3 .f4
  | .f4 => emit K.O cN.reverse .f5
  | .f5 => xferE K.Mc K.O cU .f5 .f6
  | .f6 => xferE K.Wc K.O cU .f6 .f7
  | .f7 => emit K.O cU .done
  | .done => .halt

/-! ### Machine states -/

/- The contents of the stacks, with every counter as a number. -/
private structure MS where
  x : List Bool
  f : List Tk
  a : List Tk
  wc : ℕ
  rd : ℕ
  jc : ℕ
  mc : ℕ
  qc : ℕ
  bc : ℕ
  dc : ℕ
  gc : ℕ
  rc : ℕ
  ec : ℕ
  fc : ℕ
  t : ℕ
  ze : List Bool
  zc : List Bool
  o : List Bool

/- The stacks of a machine state. -/
private def MS.stk (s : MS) : ∀ k, List (Γ k)
  | .X => s.x | .F => s.f | .A => s.a | .Wc => cnt () s.wc | .Rd => cnt () s.rd
  | .Jc => cnt () s.jc | .Mc => cnt () s.mc | .Qc => cnt () s.qc | .Bc => cnt () s.bc
  | .Dc => cnt () s.dc | .Gc => cnt () s.gc | .Rc => cnt () s.rc | .Ec => cnt () s.ec
  | .Fc => cnt () s.fc | .T => cnt () s.t | .ZE => s.ze | .ZC => s.zc | .O => s.o

/- A configuration at a label. -/
private abbrev cfg (l : Lab) (v : Bool) (s : MS) : TM2.Cfg Γ Lab Bool := ⟨some l, v, s.stk⟩

private theorem run_cfg {n : ℕ} {c : TM2.Cfg Γ Lab Bool} {l : Lab} {v : Bool} {S : ∀ k, List (Γ k)}
    {s' : MS} (h : Run prog n c ⟨some l, v, S⟩) (hS : S = s'.stk) : Run prog n c (cfg l v s') := by
  subst hS; exact h

private theorem cnt_eq_iff {m n : ℕ} : cnt () m = cnt () n ↔ m = n :=
  ⟨fun h => by simpa using congrArg List.length h, fun h => h ▸ rfl⟩

private theorem copy_s (s : MS) : Run prog (2 * s.wc + 2) (cfg .s1 false {s with rd := 0, t := 0})
    (cfg .s3 false {s with rd := s.wc, t := 0}) := by
  refine run_cfg (copy_run (M := prog) (a := K.Wc) (c := K.Rd) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .s1) (l₂ := .s2) (next := .s3) rfl rfl (by decide) (by decide) (by decide)
    s.wc 0 false {s with rd := 0, t := 0}.stk rfl rfl rfl) ?_
  funext k; cases k <;> simp [MS.stk]

/-! ### Loops -/

/- Draining a counter onto the scratch stack while pushing a word on an accumulator. -/
private theorem outU_run {self next : Lab} {k t o : K} {ut : Γ t} {w : List (Γ o)}
    (hp : prog self = outU k t o ut w self next) (hkt : k ≠ t) (hko : k ≠ o) (hto : t ≠ o)
    (u : Γ k) :
    ∀ (n : ℕ) (v : Bool) (S : ∀ k, List (Γ k)), S k = cnt u n →
      Run prog (n + 1) ⟨some self, v, S⟩ ⟨some next, false,
        update (update (update S k []) t (cnt ut n ++ S t)) o (rep w.reverse n ++ S o)⟩ := by
  intro n
  induction n with
  | zero =>
    intro v S hS
    refine Run.single ?_
    have hu : update S k [] = S := by rw [← cnt_zero u, ← hS, update_eq_self]
    simp only [hp, outU, TM2.stepAux, hS, cnt_zero, List.head?_nil, Option.isSome_none,
      List.tail_nil, id, Bool.cond_false, hu, rep_zero, List.nil_append, update_eq_self]
  | succ n ih =>
    intro v S hS
    set S₁ := update (update (update S k (cnt u n)) t (ut :: S t)) o (w.reverse ++ S o)
      with hS₁
    have h₁ : S₁ k = cnt u n := by
      rw [hS₁, update_of_ne hko, update_of_ne hkt, update_self]
    have hstep : TM2.step prog ⟨some self, v, S⟩ = some ⟨some self, true, S₁⟩ := by
      simp only [TM2.step, hp, outU, TM2.stepAux, hS, cnt_succ, List.head?_cons,
        Option.isSome_some, List.tail_cons, id, Bool.cond_true, stepAux_pushList,
        update_of_ne (Ne.symm hkt), update_of_ne (Ne.symm hko), update_of_ne (Ne.symm hto),
        hS₁]
    have key := Run.head hstep (ih true S₁ h₁)
    have hfin : update (update (update S₁ k []) t (cnt ut n ++ S₁ t)) o
        (rep w.reverse n ++ S₁ o) = update (update (update S k []) t (cnt ut (n + 1) ++ S t)) o
          (rep w.reverse (n + 1) ++ S o) := by
      funext j
      by_cases hjo : j = o
      · subst hjo
        rw [update_self, update_self, hS₁, update_self, rep_succ', List.append_assoc]
      rw [update_of_ne hjo, update_of_ne hjo]
      by_cases hjt : j = t
      · subst hjt
        rw [update_self, update_self, hS₁, update_of_ne hto, update_self]
        simp [cnt, List.replicate_succ']
      rw [update_of_ne hjt, update_of_ne hjt]
      by_cases hjk : j = k
      · subst hjk; rw [update_self, update_self]
      rw [update_of_ne hjk, update_of_ne hjk, hS₁, update_of_ne hjo, update_of_ne hjt,
        update_of_ne hjk]
    rw [hfin] at key
    exact key

/- Pushing the word `w` on `o` once for each unit of the counter `k`, keeping the counter. -/
private theorem outR_run {lo lr next : Lab} {k o : K} {w : List (Γ o)} {u : Γ k}
    (hp₁ : prog lo = outU k K.T o () w lo lr) (hp₂ : prog lr = xfer K.T [⟨k, u⟩] lr next)
    (hkT : k ≠ K.T) (hko : k ≠ o) (hTo : K.T ≠ o) (n : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hk : S k = cnt u n) (hT : S K.T = []) :
    Run prog (2 * n + 2) ⟨some lo, v, S⟩
      ⟨some next, false, update S o (rep w.reverse n ++ S o)⟩ := by
  have r₁ := outU_run hp₁ hkT hko hTo u n v S hk
  set S₁ := update (update (update S k []) K.T (cnt () n ++ S K.T)) o (rep w.reverse n ++ S o)
    with hS₁
  have h₁ : S₁ K.T = cnt () n := by
    rw [hS₁, update_of_ne hTo, update_self, hT, List.append_nil]
  have r₂ := xfer_run hp₂ (single_nodupKeys u) (by simp [hkT.symm]) () n false S₁ h₁
  have hfin : addU [⟨k, u⟩] n (update S₁ K.T []) = update S o (rep w.reverse n ++ S o) := by
    funext j
    by_cases hjk : j = k
    · subst hjk
      rw [addU_single_self, update_of_ne hkT, hS₁, update_of_ne hko, update_of_ne hkT,
        update_self, List.append_nil, update_of_ne hko, hk]
    rw [addU_single_ne _ _ _ hjk]
    by_cases hjT : j = K.T
    · subst hjT; rw [update_self, update_of_ne hTo, hT]
    rw [update_of_ne hjT]
    by_cases hjo : j = o
    · subst hjo; rw [hS₁, update_self, update_self]
    rw [hS₁, update_of_ne hjo, update_of_ne hjT, update_of_ne hjk, update_of_ne hjo]
  rw [hfin] at r₂
  exact (r₁.trans r₂).of_eq (by omega)

/-! ### Updating one stack of a machine state -/

/- The stacks of a machine state, one at a time. -/
@[simp] private theorem stk_x (s : MS) : s.stk K.X = s.x := rfl
@[simp] private theorem stk_f (s : MS) : s.stk K.F = s.f := rfl
@[simp] private theorem stk_a (s : MS) : s.stk K.A = s.a := rfl
@[simp] private theorem stk_ze (s : MS) : s.stk K.ZE = s.ze := rfl
@[simp] private theorem stk_zc (s : MS) : s.stk K.ZC = s.zc := rfl
@[simp] private theorem stk_o (s : MS) : s.stk K.O = s.o := rfl
@[simp] private theorem stk_wc (s : MS) : s.stk K.Wc = cnt () s.wc := rfl
@[simp] private theorem stk_rd (s : MS) : s.stk K.Rd = cnt () s.rd := rfl
@[simp] private theorem stk_jc (s : MS) : s.stk K.Jc = cnt () s.jc := rfl
@[simp] private theorem stk_mc (s : MS) : s.stk K.Mc = cnt () s.mc := rfl
@[simp] private theorem stk_qc (s : MS) : s.stk K.Qc = cnt () s.qc := rfl
@[simp] private theorem stk_bc (s : MS) : s.stk K.Bc = cnt () s.bc := rfl
@[simp] private theorem stk_dc (s : MS) : s.stk K.Dc = cnt () s.dc := rfl
@[simp] private theorem stk_gc (s : MS) : s.stk K.Gc = cnt () s.gc := rfl
@[simp] private theorem stk_rc (s : MS) : s.stk K.Rc = cnt () s.rc := rfl
@[simp] private theorem stk_ec (s : MS) : s.stk K.Ec = cnt () s.ec := rfl
@[simp] private theorem stk_fc (s : MS) : s.stk K.Fc = cnt () s.fc := rfl
@[simp] private theorem stk_t (s : MS) : s.stk K.T = cnt () s.t := rfl


private theorem upd_x (s : MS) (l : List Bool) : update s.stk K.X l = {s with x := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_f (s : MS) (l : List Tk) : update s.stk K.F l = {s with f := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_a (s : MS) (l : List Tk) : update s.stk K.A l = {s with a := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_ze (s : MS) (l : List Bool) : update s.stk K.ZE l = {s with ze := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_zc (s : MS) (l : List Bool) : update s.stk K.ZC l = {s with zc := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_o (s : MS) (l : List Bool) : update s.stk K.O l = {s with o := l}.stk := by
  funext k; cases k <;> rfl

private theorem upd_wc (s : MS) (n : ℕ) : update s.stk K.Wc (cnt () n) = {s with wc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_rd (s : MS) (n : ℕ) : update s.stk K.Rd (cnt () n) = {s with rd := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_jc (s : MS) (n : ℕ) : update s.stk K.Jc (cnt () n) = {s with jc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_mc (s : MS) (n : ℕ) : update s.stk K.Mc (cnt () n) = {s with mc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_qc (s : MS) (n : ℕ) : update s.stk K.Qc (cnt () n) = {s with qc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_bc (s : MS) (n : ℕ) : update s.stk K.Bc (cnt () n) = {s with bc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_dc (s : MS) (n : ℕ) : update s.stk K.Dc (cnt () n) = {s with dc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_gc (s : MS) (n : ℕ) : update s.stk K.Gc (cnt () n) = {s with gc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_rc (s : MS) (n : ℕ) : update s.stk K.Rc (cnt () n) = {s with rc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_ec (s : MS) (n : ℕ) : update s.stk K.Ec (cnt () n) = {s with ec := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_fc (s : MS) (n : ℕ) : update s.stk K.Fc (cnt () n) = {s with fc := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_t (s : MS) (n : ℕ) : update s.stk K.T (cnt () n) = {s with t := n}.stk := by
  funext k; cases k <;> rfl

private theorem upd_wc' (s : MS) (n : ℕ) :
    update s.stk K.Wc (List.replicate n ()) = {s with wc := n}.stk := upd_wc s n

private theorem upd_rd' (s : MS) (n : ℕ) :
    update s.stk K.Rd (List.replicate n ()) = {s with rd := n}.stk := upd_rd s n

private theorem upd_jc' (s : MS) (n : ℕ) :
    update s.stk K.Jc (List.replicate n ()) = {s with jc := n}.stk := upd_jc s n

private theorem upd_mc' (s : MS) (n : ℕ) :
    update s.stk K.Mc (List.replicate n ()) = {s with mc := n}.stk := upd_mc s n

private theorem upd_qc' (s : MS) (n : ℕ) :
    update s.stk K.Qc (List.replicate n ()) = {s with qc := n}.stk := upd_qc s n

private theorem upd_bc' (s : MS) (n : ℕ) :
    update s.stk K.Bc (List.replicate n ()) = {s with bc := n}.stk := upd_bc s n

private theorem upd_dc' (s : MS) (n : ℕ) :
    update s.stk K.Dc (List.replicate n ()) = {s with dc := n}.stk := upd_dc s n

private theorem upd_gc' (s : MS) (n : ℕ) :
    update s.stk K.Gc (List.replicate n ()) = {s with gc := n}.stk := upd_gc s n

private theorem upd_rc' (s : MS) (n : ℕ) :
    update s.stk K.Rc (List.replicate n ()) = {s with rc := n}.stk := upd_rc s n

private theorem upd_ec' (s : MS) (n : ℕ) :
    update s.stk K.Ec (List.replicate n ()) = {s with ec := n}.stk := upd_ec s n

private theorem upd_fc' (s : MS) (n : ℕ) :
    update s.stk K.Fc (List.replicate n ()) = {s with fc := n}.stk := upd_fc s n

private theorem upd_t' (s : MS) (n : ℕ) :
    update s.stk K.T (List.replicate n ()) = {s with t := n}.stk := upd_t s n

private theorem rep_cU_reverse (n : ℕ) : (rep cU n).reverse = rep cU n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep_succ, List.reverse_append, ih, show cU.reverse = cU from rfl, ← rep_succ', rep_succ]

/-! ### The turning costs of a block -/

/- A unary number in the token stream. -/
private def unum (k : ℕ) : List Bool := rep cU k ++ cN

/- A turning-cost entry in the token stream. -/
private def cBits (c : ℕ × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  unum c.1 ++ unum c.2.1 ++ unum c.2.2.1 ++ cI

/- An edge in the token stream. -/
private def eBits (e : ℕ × ℕ) : List Bool := unum e.1 ++ unum e.2 ++ cI

private theorem c5n_run (s : MS) (v : Bool) : Run prog 1 (cfg .c5n v s)
    (cfg .ki v {s with zc := (cN ++ cI).reverse ++ s.zc, fc := s.fc + 1}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stepAux_pushList]
  congr 3
  funext k; cases k <;> rfl

/- One turning-cost entry. -/
private theorem ent_run (s : MS) (r : ℕ) (hr : s.rc = r + 1) (ht : s.t = 0) (v : Bool) :
    Run prog (2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * s.fc + 14) (cfg .ki v s)
      (cfg .ki false {s with rc := r, fc := s.fc + 1, zc :=
        (cBits (s.jc, s.bc + s.ec, s.bc + s.fc, 1, 1)).reverse ++ s.zc}) := by
  have r₁ := decr_run_cnt (M := prog) (self := .ki) (ifZero := .kx) (ifPos := .c1o) (k := K.Rc)
    (u := ()) rfl v (S := s.stk) (n := r) (by simp [MS.stk, hr])
  rw [upd_rc] at r₁
  set s₁ := {s with rc := r}
  have r₂ := outR_run (lo := .c1o) (lr := .c1r) (next := .c1n) (k := K.Jc) (o := K.ZC) (w := cU)
    (u := ()) rfl rfl (by decide) (by decide) (by decide) s₁.jc (Flag.tag true) s₁.stk rfl
    (by simp [s₁, MS.stk, ht])
  rw [upd_zc] at r₂
  set s₂ := {s₁ with zc := rep cU.reverse s₁.jc ++ s₁.zc}
  have r₃ := emit_run (M := prog) (self := .c1n) (next := .c2o) (k := K.ZC) (xs := cN) rfl false
    s₂.stk
  rw [upd_zc] at r₃
  set s₃ := {s₂ with zc := cN.reverse ++ s₂.zc}
  have r₄ := outR_run (lo := .c2o) (lr := .c2r) (next := .c3o) (k := K.Bc) (o := K.ZC) (w := cU)
    (u := ()) rfl rfl (by decide) (by decide) (by decide) s₃.bc false s₃.stk rfl
    (by simp [s₃, s₂, s₁, MS.stk, ht])
  rw [upd_zc] at r₄
  set s₄ := {s₃ with zc := rep cU.reverse s₃.bc ++ s₃.zc}
  have r₅ := outR_run (lo := .c3o) (lr := .c3r) (next := .c3n) (k := K.Ec) (o := K.ZC) (w := cU)
    (u := ()) rfl rfl (by decide) (by decide) (by decide) s₄.ec false s₄.stk rfl
    (by simp [s₄, s₃, s₂, s₁, MS.stk, ht])
  rw [upd_zc] at r₅
  set s₅ := {s₄ with zc := rep cU.reverse s₄.ec ++ s₄.zc}
  have r₆ := emit_run (M := prog) (self := .c3n) (next := .c4o) (k := K.ZC) (xs := cN) rfl false
    s₅.stk
  rw [upd_zc] at r₆
  set s₆ := {s₅ with zc := cN.reverse ++ s₅.zc}
  have r₇ := outR_run (lo := .c4o) (lr := .c4r) (next := .c5o) (k := K.Bc) (o := K.ZC) (w := cU)
    (u := ()) rfl rfl (by decide) (by decide) (by decide) s₆.bc false s₆.stk rfl
    (by simp [s₆, s₅, s₄, s₃, s₂, s₁, MS.stk, ht])
  rw [upd_zc] at r₇
  set s₇ := {s₆ with zc := rep cU.reverse s₆.bc ++ s₆.zc}
  have r₈ := outR_run (lo := .c5o) (lr := .c5r) (next := .c5n) (k := K.Fc) (o := K.ZC) (w := cU)
    (u := ()) rfl rfl (by decide) (by decide) (by decide) s₇.fc false s₇.stk rfl
    (by simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, MS.stk, ht])
  rw [upd_zc] at r₈
  set s₈ := {s₇ with zc := rep cU.reverse s₇.fc ++ s₇.zc}
  have r₉ := c5n_run s₈ false
  have h := r₁.trans (r₂.trans (r₃.trans (r₄.trans (r₅.trans (r₆.trans (r₇.trans (r₈.trans r₉)))))))
  refine run_cfg (h.of_eq ?_) (congrArg MS.stk ?_)
  · simp only [s₇, s₆, s₅, s₄, s₃, s₂, s₁]; omega
  simp only [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, MS.mk.injEq, true_and, and_true]
  simp only [cBits, unum, List.reverse_append, rep_cU_reverse, show cU.reverse = cU from rfl,
    List.append_assoc]
  rw [add_comm s.bc s.fc, add_comm s.bc s.ec, rep_add, rep_add]
  simp only [List.append_assoc]

/- The entries of the inner loop: `r` entries with second end `B + e` and third ends
`B + f`, …, `B + (f + r - 1)`. -/
private def innerBits (X B e f r : ℕ) : List Bool :=
  (List.range r).flatMap fun i => cBits (X, B + e, B + (f + i), 1, 1)

private theorem innerBits_succ (X B e f r : ℕ) :
    innerBits X B e f (r + 1) = cBits (X, B + e, B + f, 1, 1) ++ innerBits X B e (f + 1) r := by
  simp only [innerBits, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    Nat.add_zero]
  congr 2
  funext i
  rw [show f + 1 + i = f + (i + 1) by omega]

private theorem cfg_congr {l : Lab} {v : Bool} {s s' : MS} (h : s = s') : cfg l v s = cfg l v s' :=
  h ▸ rfl

/- The inner loop of the turning costs. -/
private theorem inner_run (r : ℕ) : ∀ (s : MS) (v : Bool), s.rc = r → s.t = 0 →
    RunLe prog (r * (2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * (s.fc + r) + 14) + 1) (cfg .ki v s)
      (cfg .kx false {s with rc := 0, fc := s.fc + r, zc :=
        (innerBits s.jc s.bc s.ec s.fc r).reverse ++ s.zc}) := by
  induction r with
  | zero =>
    intro s v hr _
    have h := decr_run_zero (M := prog) (self := .ki) (ifZero := .kx) (ifPos := .c1o)
      (k := K.Rc) rfl v (S := s.stk) (by simp [MS.stk, hr])
    have hs : ({s with rc := 0, fc := s.fc + 0, zc :=
        (innerBits s.jc s.bc s.ec s.fc 0).reverse ++ s.zc} : MS) = s := by
      cases s; simp_all [innerBits]
    rw [hs]
    exact h.le (by omega)
  | succ r ih =>
    intro s v hr ht
    have h₁ := ent_run s r hr ht v
    have h₂ := ih {s with rc := r, fc := s.fc + 1, zc :=
      (cBits (s.jc, s.bc + s.ec, s.bc + s.fc, 1, 1)).reverse ++ s.zc} false rfl ht
    have h := (h₁.le le_rfl).trans h₂
    have hb : 2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * s.fc + 14 +
        (r * (2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * (s.fc + 1 + r) + 14) + 1) ≤
        (r + 1) * (2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * (s.fc + (r + 1)) + 14) + 1 := by
      rw [show s.fc + 1 + r = s.fc + (r + 1) by omega]
      nlinarith
    convert h.mono hb using 3
    · simp only; omega
    · simp only; rw [innerBits_succ, List.reverse_append, List.append_assoc]

private theorem ko_pos_run (s : MS) (g : ℕ) (hg : s.gc = g + 1) (v : Bool) :
    Run prog 1 (cfg .ko v s) (cfg .kr1 false s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, MS.stk, hg, cnt]

private theorem ko_zero_run (s : MS) (hg : s.gc = 0) (v : Bool) :
    Run prog 1 (cfg .ko v s) (cfg .kz true s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, MS.stk, hg, cnt]

private theorem kp_run (s : MS) (v : Bool) :
    Run prog 1 (cfg .kp v s)
      (cfg .kf1 (decide (s.ec = 0)) {s with rc := s.rc - 2 - if s.ec = 0 then 1 else 0}) := by
  refine Run.single ?_
  have hEc : ∀ l : List Unit, (update s.stk K.Rc l) K.Ec = cnt () s.ec := fun l => rfl
  rcases Nat.eq_zero_or_pos s.ec with h | h
  · simp only [prog, TM2.stepAux, update_idem, update_self, hEc, h, cnt, List.replicate_zero,
      List.head?_nil, Option.isNone_none, id, Bool.cond_true, decide_true, ↓reduceIte]
    simp only [cfg, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> simp [MS.stk, h, cnt, List.tail_replicate, Nat.sub_sub]
  · obtain ⟨e, he⟩ : ∃ e, s.ec = e + 1 := ⟨s.ec - 1, by omega⟩
    simp only [prog, TM2.stepAux, update_idem, update_self, hEc, he, cnt, List.replicate_succ,
      List.head?_cons, Option.isNone_some, id, Bool.cond_false, Nat.add_one_ne_zero, decide_false,
      ↓reduceIte]
    simp only [cfg, TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> simp [MS.stk, he, cnt, List.tail_replicate, Nat.sub_sub]

/- The entries of the outer loop for `e, …, e + g - 1`. -/
private def outerBits (X B D e g : ℕ) : List Bool :=
  (List.range g).flatMap fun i => innerBits X B (e + i) (e + i + 2) (cntOf D (e + i))

private theorem outerBits_succ (X B D e g : ℕ) :
    outerBits X B D e (g + 1) =
      innerBits X B e (e + 2) (cntOf D e) ++ outerBits X B D (e + 1) g := by
  simp only [outerBits, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
    Nat.add_zero]
  congr 2
  funext i
  rw [show e + 1 + i = e + (i + 1) by omega]

private theorem costsOf_bits (X B D : ℕ) : (costsOf X B D).flatMap cBits = outerBits X B D 0 D := by
  simp only [costsOf, outerBits, innerBits, List.flatMap_assoc, List.flatMap_map, zero_add]

private theorem addU_nil (n : ℕ) (S : ∀ k, List (Γ k)) : addU ([] : List (Σ k, Γ k)) n S = S := by
  funext k; rfl

private theorem kf3_run (s : MS) (v : Bool) :
    Run prog 1 (cfg .kf3 v s) (cfg .ki v {s with fc := s.fc + 2}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, cfg]
  congr 2
  funext k; cases k <;> rfl

private theorem kx2_run (s : MS) (g : ℕ) (hg : s.gc = g + 1) (v : Bool) :
    Run prog 1 (cfg .kx2 v s) (cfg .ko v {s with ec := s.ec + 1, gc := g}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, cfg]
  congr 2
  funext k; cases k <;> simp [MS.stk, hg, cnt, List.replicate_succ]

/- One round of the outer loop of the turning costs. -/
private theorem outer_step (s : MS) (g P : ℕ) (hg : s.gc = g + 1) (hr : s.rc = 0) (hf : s.fc = 0)
    (ht : s.t = 0) (hJ : s.jc ≤ P) (hB : s.bc ≤ P) (hD : s.ec + s.gc ≤ P) (v : Bool) :
    RunLe prog (12 * P * P + 30 * P + 20) (cfg .ko v s)
      (cfg .ko false {s with gc := g, ec := s.ec + 1, zc :=
        (innerBits s.jc s.bc s.ec (s.ec + 2) (cntOf (s.ec + s.gc) s.ec)).reverse ++ s.zc}) := by
  have r₁ := ko_pos_run s g hg v
  have r₂ := copy_run (M := prog) (a := K.Gc) (c := K.Rc) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .kr1) (l₂ := .kr2) (next := .kp) rfl rfl (by decide) (by decide)
    (by decide) (g + 1) 0 false s.stk (by simp [MS.stk, hg]) (by simp [MS.stk, hr])
    (by simp [MS.stk, ht])
  rw [upd_rc] at r₂
  have r₃ := kp_run {s with rc := g + 1 + 0} (Flag.tag false)
  set r := g + 1 + 0 - 2 - if s.ec = 0 then 1 else 0 with hrdef
  have hcnt : cntOf (s.ec + s.gc) s.ec = r := by
    simp only [cntOf, hrdef, hg]; split_ifs <;> omega
  have r₄ := copy_run (M := prog) (a := K.Ec) (c := K.Fc) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .kf1) (l₂ := .kf2) (next := .kf3) rfl rfl (by decide) (by decide)
    (by decide) s.ec 0 (decide (s.ec = 0)) {s with rc := r}.stk rfl (by simp [MS.stk, hf])
    (by simp [MS.stk, ht])
  rw [upd_fc] at r₄
  have r₅ := kf3_run {s with rc := r, fc := s.ec + 0} (Flag.tag false)
  have r₆ := inner_run r {s with rc := r, fc := s.ec + 0 + 2} (Flag.tag false) rfl ht
  have r₇ := xfer_run (M := prog) (self := .kx) (next := .kx2) (k := K.Fc) (ps := []) rfl
    (by simp) (by simp) () (s.ec + 0 + 2 + r) false
    {s with rc := 0, fc := s.ec + 0 + 2 + r, zc :=
      (innerBits s.jc s.bc s.ec (s.ec + 0 + 2) r).reverse ++ s.zc}.stk rfl
  rw [addU_nil, show ([] : List Unit) = cnt () 0 from rfl, upd_fc] at r₇
  have r₈ := kx2_run {s with rc := 0, fc := 0, zc :=
      (innerBits s.jc s.bc s.ec (s.ec + 0 + 2) r).reverse ++ s.zc} g hg (Flag.tag false)
  have h := (r₁.le le_rfl).trans ((r₂.le le_rfl).trans ((r₃.le le_rfl).trans ((r₄.le le_rfl).trans
    ((r₅.le le_rfl).trans (r₆.trans ((r₇.le le_rfl).trans (r₈.le le_rfl)))))))
  have hr' : r ≤ P := by omega
  have hb : 1 + (2 * (g + 1) + 2 + (1 + (2 * s.ec + 2 + (1 + (r * (2 * s.jc + 4 * s.bc +
      2 * s.ec + 2 * (s.ec + 0 + 2 + r) + 14) + 1 + (s.ec + 0 + 2 + r + 1 + 1)))))) ≤
      12 * P * P + 30 * P + 20 := by
    have : r * (2 * s.jc + 4 * s.bc + 2 * s.ec + 2 * (s.ec + 0 + 2 + r) + 14) ≤
        P * (12 * P + 18) := by
      apply Nat.mul_le_mul hr'; omega
    nlinarith
  convert h.mono hb using 3
  · rfl
  · simp only [add_zero, hcnt]

/- The outer loop of the turning costs. -/
private theorem outer_run (P : ℕ) (g : ℕ) : ∀ (s : MS) (v : Bool), s.gc = g → s.rc = 0 → s.fc = 0 →
    s.t = 0 → s.jc ≤ P → s.bc ≤ P → s.ec + s.gc ≤ P →
    RunLe prog (g * (12 * P * P + 30 * P + 20) + 1) (cfg .ko v s)
      (cfg .kz true {s with gc := 0, ec := s.ec + g, zc :=
        (outerBits s.jc s.bc (s.ec + s.gc) s.ec g).reverse ++ s.zc}) := by
  induction g with
  | zero =>
    intro s v hg _ _ _ _ _ _
    have h := ko_zero_run s hg v
    have hs : ({s with gc := 0, ec := s.ec + 0, zc :=
        (outerBits s.jc s.bc (s.ec + s.gc) s.ec 0).reverse ++ s.zc} : MS) = s := by
      cases s; simp_all [outerBits]
    rw [hs]
    exact h.le (by omega)
  | succ g ih =>
    intro s v hg hr hf ht hJ hB hD
    have h₁ := outer_step s g P hg hr hf ht hJ hB hD v
    have h₂ := ih {s with gc := g, ec := s.ec + 1, zc :=
        (innerBits s.jc s.bc s.ec (s.ec + 2) (cntOf (s.ec + s.gc) s.ec)).reverse ++ s.zc} false
      rfl hr hf ht hJ hB (by simp only; omega)
    have h := h₁.trans h₂
    have hb : 12 * P * P + 30 * P + 20 + (g * (12 * P * P + 30 * P + 20) + 1) ≤
        (g + 1) * (12 * P * P + 30 * P + 20) + 1 := le_of_eq (by ring)
    convert h.mono hb using 3
    · simp only; omega
    · simp only
      rw [show s.ec + 1 + g = s.ec + s.gc by omega, outerBits_succ, List.reverse_append,
        List.append_assoc]

private theorem kz4_run (s : MS) (v : Bool) :
    Run prog 1 (cfg .kz4 v s) (cfg .rh v {s with jc := s.jc + 1}) := by
  refine Run.single ?_
  simp only [prog, incr, TM2.stepAux, cfg]
  congr 2
  funext k; cases k <;> simp [MS.stk, cnt, List.replicate_succ]

/- The turning costs of a block, from `k0` back to the head of the rounds. -/
private theorem cost_run (P : ℕ) (s : MS) (v : Bool) (hg : s.gc = 0) (hr : s.rc = 0) (hf : s.fc = 0)
    (he : s.ec = 0) (ht : s.t = 0) (hJ : s.jc ≤ P) (hB : s.bc ≤ P) (hD : s.dc ≤ P) :
    RunLe prog (s.dc * (12 * P * P + 30 * P + 20) + 4 * s.dc + s.qc + 7) (cfg .k0 v s)
      (cfg .rh false {s with bc := s.bc + s.dc, dc := 0, qc := 0, jc := s.jc + 1, zc :=
        ((costsOf s.jc s.bc s.dc).flatMap cBits).reverse ++ s.zc}) := by
  have r₁ := copy_run (M := prog) (a := K.Dc) (c := K.Gc) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .k0) (l₂ := .k1) (next := .ko) rfl rfl (by decide) (by decide)
    (by decide) s.dc 0 v s.stk rfl (by simp [MS.stk, hg]) (by simp [MS.stk, ht])
  rw [upd_gc] at r₁
  have r₂ := outer_run P s.dc {s with gc := s.dc + 0} (Flag.tag false) (by simp) hr hf ht hJ hB
    (by simp only; omega)
  have r₃ := xfer_run (M := prog) (self := .kz) (next := .kz2) (k := K.Ec) (ps := []) rfl
    (by simp) (by simp) () (s.ec + s.dc) true
    {s with gc := 0, ec := s.ec + s.dc, zc :=
      (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc}.stk rfl
  rw [addU_nil, show ([] : List Unit) = cnt () 0 from rfl, upd_ec] at r₃
  have r₄ := xfer_run (M := prog) (self := .kz2) (next := .kz3) (k := K.Dc) (ps := [⟨.Bc, ()⟩])
    rfl (single_nodupKeys _) (by decide) () s.dc false
    {s with gc := 0, ec := 0, zc :=
      (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc}.stk rfl
  have r₅ := xfer_run (M := prog) (self := .kz3) (next := .kz4) (k := K.Qc) (ps := []) rfl
    (by simp) (by simp) () s.qc false
    {s with gc := 0, ec := 0, dc := 0, bc := s.bc + s.dc, zc :=
      (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc}.stk rfl
  rw [addU_nil, show ([] : List Unit) = cnt () 0 from rfl, upd_qc] at r₅
  have r₆ := kz4_run {s with gc := 0, ec := 0, dc := 0, qc := 0, bc := s.bc + s.dc, zc :=
      (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc} false
  have hS₄ : addU [⟨K.Bc, ()⟩] s.dc (update {s with gc := 0, ec := 0, zc :=
      (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc}.stk K.Dc []) =
      {s with gc := 0, ec := 0, dc := 0, bc := s.bc + s.dc, zc :=
        (outerBits s.jc s.bc (s.ec + (s.dc + 0)) s.ec s.dc).reverse ++ s.zc}.stk := by
    funext k; cases k <;> simp [MS.stk, addU, cnt, add_comm]
  rw [hS₄] at r₄
  have h := (r₁.le le_rfl).trans (r₂.trans ((r₃.le le_rfl).trans ((r₄.le le_rfl).trans
    ((r₅.le le_rfl).trans (r₆.le le_rfl)))))
  have hb : 2 * s.dc + 2 + (s.dc * (12 * P * P + 30 * P + 20) + 1 + (s.ec + s.dc + 1 +
      (s.dc + 1 + (s.qc + 1 + 1)))) ≤ s.dc * (12 * P * P + 30 * P + 20) + 4 * s.dc + s.qc + 7 := by
    rw [he]; omega
  convert h.mono hb using 3
  simp [he, costsOf_bits]

/-! ### The edges of a block -/

private theorem em_ret_run (pl : Plan) (h1 : pl.1.val = 0) (h2 : pl.2.1.val = 0) (s : MS)
    (v : Bool) :
    Run prog 1 (cfg (.em pl) v s) (cfg (retLab pl.2.2) v s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, h1, h2]

private theorem em_go_run (pl : Plan) (h : ¬(pl.1.val = 0 ∧ pl.2.1.val = 0)) (s : MS) (v : Bool) :
    Run prog 1 (cfg (.em pl) v s) (cfg (.eo1 pl) v s) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, h, ↓reduceIte]

private theorem en1_run (pl : Plan) (s : MS) (v : Bool) :
    Run prog 1 (cfg (.en1 pl) v s)
      (cfg (if pl.1.val ≠ 0 then .en2 pl else .eo2 pl) v {s with ze := cN.reverse ++ s.ze}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stepAux_pushList]
  congr 2
  funext k; cases k <;> rfl

private theorem en2_run (pl : Plan) (s : MS) (v : Bool) :
    Run prog 1 (cfg (.en2 pl) v s)
      (cfg (.em (nextPlan pl)) v {s with ze := (cN ++ cI).reverse ++ s.ze, dc := s.dc + 1}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stepAux_pushList]
  congr 2
  funext k; cases k <;> rfl

/- One edge of a plan: an apex edge while apex edges are left, then petal edges. -/
private theorem edge_run (pl : Plan) (h : ¬(pl.1.val = 0 ∧ pl.2.1.val = 0)) (s : MS) (v : Bool)
    (ht : s.t = 0) :
    RunLe prog (2 * s.jc + 2 * s.qc + 8) (cfg (.em pl) v s)
      (cfg (.em (nextPlan pl)) false {s with dc := s.dc + 1, ze :=
        (eBits (s.jc, if pl.1.val ≠ 0 then 0 else s.qc)).reverse ++ s.ze}) := by
  have r₁ := em_go_run pl h s v
  have r₂ := outR_run (lo := .eo1 pl) (lr := .er1 pl) (next := .en1 pl) (k := K.Jc) (o := K.ZE)
    (w := cU) (u := ()) rfl rfl (by decide) (by decide) (by decide) s.jc v s.stk rfl
    (by simp [MS.stk, ht])
  rw [upd_ze] at r₂
  have r₃ := en1_run pl {s with ze := rep cU.reverse s.jc ++ s.ze} false
  by_cases ha : pl.1.val ≠ 0
  · rw [ite_eq_left ha] at r₃
    have r₄ := en2_run pl {s with ze := cN.reverse ++ (rep cU.reverse s.jc ++ s.ze)} false
    have hh := (r₁.le le_rfl).trans ((r₂.le le_rfl).trans ((r₃.le le_rfl).trans (r₄.le le_rfl)))
    have hb : 1 + (2 * s.jc + 2 + (1 + 1)) ≤ 2 * s.jc + 2 * s.qc + 8 := by omega
    convert hh.mono hb using 3
    simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, eBits, unum, rep_zero, List.nil_append,
      List.reverse_append, rep_cU_reverse, show cU.reverse = cU from rfl, List.append_assoc]
  · rw [ite_eq_right ha] at r₃
    have r₄ := outR_run (lo := .eo2 pl) (lr := .er2 pl) (next := .en2 pl) (k := K.Qc)
      (o := K.ZE) (w := cU) (u := ()) rfl rfl (by decide) (by decide) (by decide) s.qc false
      {s with ze := cN.reverse ++ (rep cU.reverse s.jc ++ s.ze)}.stk rfl (by simp [MS.stk, ht])
    rw [upd_ze] at r₄
    have r₅ := en2_run pl {s with ze := rep cU.reverse s.qc ++
      (cN.reverse ++ (rep cU.reverse s.jc ++ s.ze))} false
    have hh := (r₁.le le_rfl).trans ((r₂.le le_rfl).trans ((r₃.le le_rfl).trans
      ((r₄.le le_rfl).trans (r₅.le le_rfl))))
    have hb : 1 + (2 * s.jc + 2 + (1 + (2 * s.qc + 2 + 1))) ≤ 2 * s.jc + 2 * s.qc + 8 := by omega
    convert hh.mono hb using 3
    simp only [ha, ↓reduceIte, eBits, unum, List.reverse_append, rep_cU_reverse,
      show cU.reverse = cU from rfl, List.append_assoc]

/- The edges of a plan: `a` apex edges and then `p` petal edges at the clause vertex `Q`. -/
private def planEdges (X Q a p : ℕ) : List (ℕ × ℕ) :=
  List.replicate a (X, 0) ++ List.replicate p (X, Q)

/- A whole plan. -/
private theorem plan_run : ∀ (n : ℕ) (pl : Plan) (s : MS) (v : Bool), pl.1.val + pl.2.1.val = n →
    s.t = 0 → ∃ v', RunLe prog (n * (2 * s.jc + 2 * s.qc + 8) + 1) (cfg (.em pl) v s)
      (cfg (retLab pl.2.2) v' {s with dc := s.dc + n, ze :=
        ((planEdges s.jc s.qc pl.1.val pl.2.1.val).flatMap eBits).reverse ++ s.ze}) := by
  intro n
  induction n with
  | zero =>
    intro pl s v hn _
    refine ⟨v, ?_⟩
    have h := em_ret_run pl (by omega) (by omega) s v
    have hs : ({s with dc := s.dc + 0, ze :=
        ((planEdges s.jc s.qc pl.1.val pl.2.1.val).flatMap eBits).reverse ++ s.ze} : MS) = s := by
      have h1 : pl.1.val = 0 := by omega
      have h2 : pl.2.1.val = 0 := by omega
      cases s; simp [planEdges, h1, h2]
    rw [hs]
    exact h.le (by omega)
  | succ n ih =>
    intro pl s v hn ht
    have hne : ¬(pl.1.val = 0 ∧ pl.2.1.val = 0) := by omega
    have h₁ := edge_run pl hne s v ht
    obtain ⟨a, p, ret⟩ := pl
    have hnext : (nextPlan (a, p, ret)).1.val + (nextPlan (a, p, ret)).2.1.val = n := by
      simp only [nextPlan]
      split_ifs <;> simp_all
      omega
    obtain ⟨v', h₂⟩ := ih (nextPlan (a, p, ret)) {s with dc := s.dc + 1, ze :=
      (eBits (s.jc, if a.val ≠ 0 then 0 else s.qc)).reverse ++ s.ze} false hnext ht
    refine ⟨v', ?_⟩
    have hret : (nextPlan (a, p, ret)).2.2 = ret := by simp only [nextPlan]; split_ifs <;> rfl
    rw [hret] at h₂
    have hb : 2 * s.jc + 2 * s.qc + 8 + (n * (2 * s.jc + 2 * s.qc + 8) + 1) ≤
        (n + 1) * (2 * s.jc + 2 * s.qc + 8) + 1 := le_of_eq (by ring)
    convert (h₁.trans h₂).mono hb using 3
    · simp only; omega
    · simp only
      by_cases ha : a.val ≠ 0
      · have hpl : (nextPlan (a, p, ret)).1.val = a.val - 1 ∧
            (nextPlan (a, p, ret)).2.1.val = p.val := by
          simp [nextPlan, ha]
        rw [hpl.1, hpl.2, ite_eq_left ha]
        obtain ⟨a', ha'⟩ : ∃ a', a.val = a' + 1 := ⟨a.val - 1, by omega⟩
        rw [ha', show a' + 1 - 1 = a' by omega]
        simp only [planEdges, List.replicate_succ, List.cons_append, List.flatMap_cons,
          List.reverse_append, List.append_assoc]
      · have hpl : (nextPlan (a, p, ret)).1.val = 0 ∧
            (nextPlan (a, p, ret)).2.1.val = p.val - 1 := by
          simp [nextPlan, ha]
        rw [hpl.1, hpl.2, ite_eq_right ha]
        have ha0 : a.val = 0 := by omega
        have hp0 : p.val ≠ 0 := fun h => hne ⟨ha0, h⟩
        obtain ⟨p', hp'⟩ : ∃ p', p.val = p' + 1 := ⟨p.val - 1, by omega⟩
        rw [ha0, hp', show p' + 1 - 1 = p' by omega]
        simp only [planEdges, List.replicate_succ, List.replicate_zero, List.nil_append,
          List.flatMap_cons, List.reverse_append, List.append_assoc]

/-! ### The walk over the clauses -/

/- The formula tokens of the slots from `j` on of every clause. -/
private def ftoks (φ : Cslib.Complexity.DenseSAT.CNF) (j : ℕ) : List Tk :=
  φ.flatMap fun c => (c.drop j).map Tk.sl ++ [Tk.cl]

private theorem cp_sl_run (st : St) (o : Option Bool) (s : MS) (A : List Tk)
    (hA : s.a = Tk.sl o :: A)
    (v : Bool) :
    Run prog 1 (cfg (.cp st) v s)
      (cfg (.cp st) (o != some false) {s with a := A, f := Tk.sl o :: s.f}) := by
  refine Run.single ?_
  rcases o with _ | _ | _ <;> simp [prog, TM2.stepAux, hA, upd_a, upd_f]

private theorem cp_cl_run (st : St) (s : MS) (A : List Tk) (hA : s.a = Tk.cl :: A) (v : Bool) :
    Run prog 1 (cfg (.cp st) v s)
      (cfg (.wk st) true {s with a := A, f := Tk.cl :: s.f, qc := s.qc + 1}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stk_a, hA, List.head?_cons, Option.isNone_some, id_eq,
    decide_true, List.tail_cons, upd_a, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, stk_f,
    upd_f, stk_qc, Option.some.injEq, decide_false, cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
    TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> rfl

/- Copying the rest of a clause. -/
private theorem cp_run (st : St) (rest : List (Option Bool)) : ∀ (s : MS) (A : List Tk) (v : Bool),
    s.a = rest.map Tk.sl ++ Tk.cl :: A → ∃ v',
    Run prog (rest.length + 1) (cfg (.cp st) v s)
      (cfg (.wk st) v' {s with qc := s.qc + 1, a := A, f :=
        Tk.cl :: (rest.map Tk.sl).reverse ++ s.f}) := by
  induction rest with
  | nil =>
    intro s A v hA
    exact ⟨_, by simpa using cp_cl_run st s A (by simpa using hA) v⟩
  | cons o rest ih =>
    intro s A v hA
    have h₁ := cp_sl_run st o s (rest.map Tk.sl ++ Tk.cl :: A) (by simpa using hA) v
    obtain ⟨v', h₂⟩ := ih {s with a := rest.map Tk.sl ++ Tk.cl :: A, f := Tk.sl o :: s.f} A _ rfl
    refine ⟨v', ?_⟩
    have h := (h₁.trans h₂).of_eq (show 1 + (rest.length + 1) = (o :: rest).length + 1 by
      simp only [List.length_cons]; omega)
    convert h using 3
    simp

private theorem wk_nil_run (st : St) (s : MS) (hA : s.a = []) (v : Bool) :
    Run prog 2 (cfg (.wk st) v s) (cfg (.em (finPlan st)) true s) := by
  refine Run.head (d := cfg (.fz st) true s) ?_ (Run.single ?_)
  · simp [prog, TM2.stepAux, hA]
  · simp [prog, TM2.stepAux]

private theorem wk_cl_run (st : St) (s : MS) (A : List Tk) (hA : s.a = Tk.cl :: A) (v : Bool) :
    Run prog 1 (cfg (.wk st) v s)
      (cfg (.wk st) true {s with a := A, f := Tk.cl :: s.f, qc := s.qc + 1}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stk_a, hA, List.head?_cons, Option.isNone_some, id_eq,
    decide_true, List.tail_cons, upd_a, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne, stk_f,
    upd_f, stk_qc, Option.some.injEq, decide_false, cond_eq_ite, Bool.false_eq_true, ↓reduceIte,
    TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> rfl

private theorem wk_none_run (st : St) (s : MS) (A : List Tk) (hA : s.a = Tk.sl none :: A)
    (v : Bool) :
    Run prog 1 (cfg (.wk st) v s) (cfg (.cp st) true {s with a := A}) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hA, upd_a]

private theorem wk_some_run (st : St) (b : Bool) (s : MS) (A : List Tk)
    (hA : s.a = Tk.sl (some b) :: A)
    (v : Bool) : Run prog 1 (cfg (.wk st) v s) (cfg (.em (occPlan st b)) b {s with a := A}) := by
  refine Run.single ?_
  cases b <;> simp [prog, TM2.stepAux, hA, upd_a]

/- The state of the walk after an occurrence of sign `b`. -/
private def occStep : St → Bool → St
  | none, b => some (b, b)
  | some (b₀, _), b => some (b₀, b)

private theorem occPlan_ret (st : St) (b : Bool) : (occPlan st b).2.2 = some (occStep st b) := by
  cases st with
  | none => rfl
  | some p => obtain ⟨b₀, q⟩ := p; rfl

/- The state of the walk after a clause. -/
private def clStep (j : ℕ) (st : St) (c : Cslib.Complexity.DenseSAT.Clause) : St :=
  match c.drop j with
  | some b :: _ => occStep st b
  | _ => st

/- The edges of a clause in the walk. -/
private def clEdges (X Q j : ℕ) (st : St) (c : Cslib.Complexity.DenseSAT.Clause) : List (ℕ × ℕ) :=
  match c.drop j with
  | some b :: _ => planEdges X Q (occPlan st b).1.val (occPlan st b).2.1.val
  | _ => []

private theorem length_planEdges (X Q a p : ℕ) : (planEdges X Q a p).length = a + p := by
  simp [planEdges]

private theorem drop_succ_of_drop {j : ℕ} {c : Cslib.Complexity.DenseSAT.Clause} {o : Option Bool}
    {rest : Cslib.Complexity.DenseSAT.Clause} (h : c.drop j = o :: rest) :
    c.drop (j + 1) = rest := by
  rw [← List.drop_drop, h]; rfl

/- One clause of the walk. -/
private theorem clause_run (j : ℕ) (c : Cslib.Complexity.DenseSAT.Clause) (st : St) (s : MS)
    (A : List Tk) (v : Bool) (hA : s.a = (c.drop j).map Tk.sl ++ Tk.cl :: A) (ht : s.t = 0) :
    ∃ v', RunLe prog (8 * s.jc + 8 * s.qc + 40 + c.length) (cfg (.wk st) v s)
      (cfg (.wk (clStep j st c)) v'
        {s with
          a := A, qc := s.qc + 1, dc := s.dc + (clEdges s.jc s.qc j st c).length,
          f := Tk.cl :: ((c.drop (j + 1)).map Tk.sl).reverse ++ s.f,
          ze := ((clEdges s.jc s.qc j st c).flatMap eBits).reverse ++ s.ze}) := by
  rcases hc : c.drop j with _ | ⟨o, rest⟩
  · have hc1 : c.drop (j + 1) = [] := by rw [← List.drop_drop, hc]; rfl
    rw [hc] at hA
    have h := wk_cl_run st s A (by simpa using hA) v
    refine ⟨true, ?_⟩
    have hs : clStep j st c = st := by simp [clStep, hc]
    have he : clEdges s.jc s.qc j st c = [] := by simp [clEdges, hc]
    rw [hs, he, hc1]
    convert h.le (show 1 ≤ 8 * s.jc + 8 * s.qc + 40 + c.length by omega) using 3 <;> simp
  · have hc1 := drop_succ_of_drop hc
    rw [hc] at hA
    have hlen : rest.length + 1 ≤ c.length := by
      have := congrArg List.length hc
      simp only [List.length_drop, List.length_cons] at this
      omega
    rcases o with _ | b
    · have h₁ := wk_none_run st s (rest.map Tk.sl ++ Tk.cl :: A) (by simpa using hA) v
      obtain ⟨v', h₂⟩ := cp_run st rest {s with a := rest.map Tk.sl ++ Tk.cl :: A} A true rfl
      refine ⟨v', ?_⟩
      have hs : clStep j st c = st := by simp [clStep, hc]
      have he : clEdges s.jc s.qc j st c = [] := by simp [clEdges, hc]
      rw [hs, he, hc1]
      convert (h₁.trans h₂).le
        (show 1 + (rest.length + 1) ≤ 8 * s.jc + 8 * s.qc + 40 + c.length by omega) using 3
      simp
    · have h₁ := wk_some_run st b s (rest.map Tk.sl ++ Tk.cl :: A) (by simpa using hA) v
      have hn : (occPlan st b).1.val + (occPlan st b).2.1.val ≤ 4 := by
        have h1 := (occPlan st b).1.isLt
        have h2 := (occPlan st b).2.1.isLt
        omega
      obtain ⟨v₂, h₂⟩ := plan_run _ (occPlan st b) {s with a := rest.map Tk.sl ++ Tk.cl :: A} b
        rfl ht
      rw [occPlan_ret] at h₂
      obtain ⟨v₃, h₃⟩ := cp_run (occStep st b) rest
        {s with
          a := rest.map Tk.sl ++ Tk.cl :: A,
          dc := s.dc + ((occPlan st b).1.val + (occPlan st b).2.1.val),
          ze := ((planEdges s.jc s.qc (occPlan st b).1.val (occPlan st b).2.1.val).flatMap
            eBits).reverse ++ s.ze} A v₂ rfl
      refine ⟨v₃, ?_⟩
      have hs : clStep j st c = occStep st b := by simp [clStep, hc]
      have he : clEdges s.jc s.qc j st c =
          planEdges s.jc s.qc (occPlan st b).1.val (occPlan st b).2.1.val := by
        simp [clEdges, hc]
      rw [hs, he, hc1, length_planEdges]
      have hb : 1 + ((((occPlan st b).1.val + (occPlan st b).2.1.val) *
          (2 * s.jc + 2 * s.qc + 8) + 1) + (rest.length + 1)) ≤
          8 * s.jc + 8 * s.qc + 40 + c.length := by
        have := Nat.mul_le_mul_right (2 * s.jc + 2 * s.qc + 8) hn
        omega
      convert ((h₁.le le_rfl).trans (h₂.trans (h₃.le le_rfl))).mono hb using 3

/- The edges and the final state of the walk over the clauses `cs`, the first at the clause
vertex `Q`. -/
private def walkE (X j : ℕ) : St → ℕ → Cslib.Complexity.DenseSAT.CNF → List (ℕ × ℕ) × St
  | st, _, [] => ([], st)
  | st, Q, c :: cs =>
    (clEdges X Q j st c ++ (walkE X j (clStep j st c) (Q + 1) cs).1,
      (walkE X j (clStep j st c) (Q + 1) cs).2)

/- The walk over the clauses. -/
private theorem walk_run (j : ℕ) (cs : Cslib.Complexity.DenseSAT.CNF) : ∀ (st : St) (s : MS)
    (A : List Tk) (v : Bool), s.a = ftoks cs j ++ A → s.t = 0 → ∃ v',
    RunLe prog (cs.length * (8 * s.jc + 8 * (s.qc + cs.length) + 40) + (cs.map List.length).sum)
      (cfg (.wk st) v s)
      (cfg (.wk (walkE s.jc j st s.qc cs).2) v'
        {s with
          a := A, qc := s.qc + cs.length, dc := s.dc + (walkE s.jc j st s.qc cs).1.length,
          f := (ftoks cs (j + 1)).reverse ++ s.f,
          ze := ((walkE s.jc j st s.qc cs).1.flatMap eBits).reverse ++ s.ze}) := by
  induction cs with
  | nil =>
    intro st s A v hA _
    refine ⟨v, ?_⟩
    have hs : ({s with
        a := A, qc := s.qc + 0, dc := s.dc + 0, f := ([] : List Tk).reverse ++ s.f,
        ze := ([] : List Bool).reverse ++ s.ze} : MS) = s := by
      cases s; simp_all [ftoks]
    simp only [walkE, List.length_nil, List.flatMap_nil, ftoks, List.flatMap_nil] at hs ⊢
    rw [hs]
    exact RunLe.refl _ _
  | cons c cs ih =>
    intro st s A v hA ht
    obtain ⟨v₁, h₁⟩ := clause_run j c st s (ftoks cs j ++ A) v
      (by rw [hA]; simp [ftoks, List.append_assoc]) ht
    obtain ⟨v₂, h₂⟩ := ih (clStep j st c)
      {s with
        a := ftoks cs j ++ A, qc := s.qc + 1, dc := s.dc + (clEdges s.jc s.qc j st c).length,
        f := Tk.cl :: ((c.drop (j + 1)).map Tk.sl).reverse ++ s.f,
        ze := ((clEdges s.jc s.qc j st c).flatMap eBits).reverse ++ s.ze} A v₁ rfl ht
    refine ⟨v₂, ?_⟩
    have hb : 8 * s.jc + 8 * s.qc + 40 + c.length +
        (cs.length * (8 * s.jc + 8 * (s.qc + 1 + cs.length) + 40) + (cs.map List.length).sum) ≤
        (cs.length + 1) * (8 * s.jc + 8 * (s.qc + (cs.length + 1)) + 40) +
          ((c :: cs).map List.length).sum := by
      simp only [List.map_cons, List.sum_cons]
      rw [show s.qc + 1 + cs.length = s.qc + (cs.length + 1) by omega]
      nlinarith
    convert (h₁.trans h₂).mono hb using 3
    · simp only [walkE]
    · simp [ftoks, List.append_assoc]
    · simp only [List.length_cons]; omega
    · simp only [walkE, List.length_append]; omega
    · simp only [walkE, List.flatMap_append, List.reverse_append, List.append_assoc]

/-! ### The walk builds the block -/

/- The occurrences of variable `j` in the clauses `cs`, the first at the clause vertex `Q`. -/
private def occR (Q j : ℕ) : Cslib.Complexity.DenseSAT.CNF → List (ℕ × Bool)
  | [] => []
  | c :: cs => (match c.drop j with
      | some b :: _ => [(Q, b)]
      | _ => []) ++ occR (Q + 1) j cs

private theorem occR_eq (Q j : ℕ) (φ : Cslib.Complexity.DenseSAT.CNF) :
    occR Q j φ = (List.range φ.length).filterMap fun i =>
      ((φ.getD i []).getD j none).map fun b => (Q + i, b) := by
  induction φ generalizing Q with
  | nil => rfl
  | cons c cs ih =>
    rw [occR, ih, List.length_cons, List.range_succ_eq_map, List.filterMap_cons,
      List.filterMap_map]
    have hhead : (c.getD j none) = match c.drop j with
        | some b :: _ => some b
        | _ => none := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
      rcases c.drop j with _ | ⟨_ | b, _⟩ <;> rfl
    have hf : ((fun i => (((c :: cs).getD i []).getD j none).map fun b => (Q + i, b)) ∘
        Nat.succ) = fun i => ((cs.getD i []).getD j none).map fun b => (Q + 1 + i, b) := by
      funext i
      simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
      rw [show Q + (i + 1) = Q + 1 + i by omega]
    rw [hf]
    simp only [List.getD_cons_zero, hhead, Nat.add_zero]
    rcases c.drop j with _ | ⟨_ | b, _⟩ <;> rfl

private theorem occ_eq_occR (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) :
    occ φ W j = occR (W + 1) j φ := by
  rw [occR_eq]; rfl

/- The edges and the final state of the walk over the occurrences `qs`. -/
private def foldOcc (X : ℕ) : St → List (ℕ × Bool) → List (ℕ × ℕ) × St
  | st, [] => ([], st)
  | st, (Q, b) :: qs => (planEdges X Q (occPlan st b).1.val (occPlan st b).2.1.val ++
      (foldOcc X (occStep st b) qs).1, (foldOcc X (occStep st b) qs).2)

private theorem walkE_eq (X j : ℕ) (cs : Cslib.Complexity.DenseSAT.CNF) :
    ∀ (st : St) (Q : ℕ), walkE X j st Q cs = foldOcc X st (occR Q j cs) := by
  induction cs with
  | nil => intro st Q; rfl
  | cons c cs ih =>
    intro st Q
    simp only [walkE, occR, clEdges, clStep]
    rcases c.drop j with _ | ⟨_ | b, _⟩
    · simp only [List.nil_append, ih]
    · simp only [List.nil_append, ih]
    · simp only [List.singleton_append, foldOcc, ih]

/- The edges at the end of the walk. -/
private def finEdges (X : ℕ) (st : St) : List (ℕ × ℕ) :=
  planEdges X 0 (finPlan st).1.val (finPlan st).2.1.val

private theorem gap_eq (X : ℕ) (b b' : Bool) :
    gap X b b' = List.replicate (gapLen b b').val (X, 0) := by
  unfold gap gapLen; split_ifs <;> rfl

private theorem chain_cons_cons' (X : ℕ) (b₀ : Bool) (Q Q' : ℕ) (b b' : Bool)
    (rest : List (ℕ × Bool)) : chain X b₀ ((Q, b) :: (Q', b') :: rest) =
      petal X Q ++ gap X b b' ++ chain X b₀ ((Q', b') :: rest) := rfl

private theorem chain_eq_fold (X : ℕ) (b₀ : Bool) :
    ∀ (Q : ℕ) (b : Bool) (rest : List (ℕ × Bool)), chain X b₀ ((Q, b) :: rest) =
      petal X Q ++ ((foldOcc X (some (b₀, b)) rest).1 ++
        finEdges X (foldOcc X (some (b₀, b)) rest).2) := by
  intro Q b rest
  induction rest generalizing Q b with
  | nil =>
    simp only [chain, foldOcc, List.nil_append, finEdges, finPlan, planEdges, Fin.val_zero,
      List.replicate_zero, List.append_nil, gap_eq]
  | cons q rest ih =>
    obtain ⟨Q', b'⟩ := q
    rw [chain_cons_cons', ih]
    simp only [foldOcc, occPlan, occStep, planEdges, gap_eq, petal, List.append_assoc]
    rfl

private theorem block_eq_fold (X : ℕ) (qs : List (ℕ × Bool)) :
    block X qs = (foldOcc X none qs).1 ++ finEdges X (foldOcc X none qs).2 := by
  cases qs with
  | nil => rfl
  | cons q rest =>
    obtain ⟨Q, b⟩ := q
    rw [block, chain_eq_fold]
    simp only [foldOcc, occPlan, occStep, planEdges, petal, List.append_assoc]
    rfl

/-! ### Moving the formula -/

private theorem mvTk_run {self next : Lab} (hp : prog self = mvTk self next) (F : List Tk) :
    ∀ (s : MS) (v : Bool), s.f = F → ∃ v',
      Run prog (F.length + 1) (cfg self v s)
        (cfg next v' {s with f := [], a := F.reverse ++ s.a}) := by
  induction F with
  | nil =>
    intro s v hF
    refine ⟨true, Run.single ?_⟩
    have hs : ({s with f := [], a := ([] : List Tk).reverse ++ s.a} : MS) = s := by
      cases s; simp_all
    rw [hs]
    simp [hp, mvTk, TM2.stepAux, hF]
  | cons x F ih =>
    intro s v hF
    obtain ⟨v', h⟩ := ih {s with f := F, a := x :: s.a} _ rfl
    refine ⟨v', ?_⟩
    have h₁ : TM2.step prog (cfg self v s) = some (cfg self
        (match x with | .cl => true | .sl none => true | .sl (some b) => b)
        {s with f := F, a := x :: s.a}) := by
      rcases x with _ | _ | _ | _ <;> simp [hp, mvTk, TM2.stepAux, hF, upd_a, upd_f]
    have := Run.head h₁ h
    convert this using 3
    simp

/-! ### One round -/

/- The edge stream of the blocks before `j`. -/
private def Epre (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) : List Bool :=
  ((List.range j).flatMap (blk φ W)).flatMap eBits

/- The turning-cost stream of the blocks before `j`. -/
private def Cpre (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) : List Bool :=
  ((List.range j).flatMap fun i => costsOf (i + 1) (base φ W i) (blk φ W i).length).flatMap cBits

/- The machine state at the head of round `j`. -/
private def pre (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) : MS where
  x := []
  f := []
  a := ftoks φ j
  wc := W
  rd := W - j
  jc := j + 1
  mc := φ.length
  qc := 0
  bc := base φ W j
  dc := 0
  gc := 0
  rc := 0
  ec := 0
  fc := 0
  t := 0
  ze := (Epre φ W j).reverse
  zc := (Cpre φ W j).reverse
  o := []

private theorem length_ftoks_le (φ : Cslib.Complexity.DenseSAT.CNF) (j : ℕ) :
    (ftoks φ j).length ≤ (φ.map List.length).sum + φ.length := by
  induction φ with
  | nil => simp [ftoks]
  | cons c cs ih =>
    simp only [ftoks, List.flatMap_cons, List.length_append, List.length_map, List.length_drop,
      List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ih ⊢
    omega

private theorem blk_eq_walk (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) :
    blk φ W j = (walkE (j + 1) j none (W + 1) φ).1 ++
      finEdges (j + 1) (walkE (j + 1) j none (W + 1) φ).2 := by
  rw [blk, block_eq_fold, occ_eq_occR, walkE_eq]

private theorem base_succ (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) :
    base φ W (j + 1) = base φ W j + (blk φ W j).length := by
  simp [base, List.range_succ]

private theorem planEdges_zero (X Q a : ℕ) : planEdges X Q a 0 = planEdges X 0 a 0 := by
  simp [planEdges]

private theorem finPlan_p (st : St) : (finPlan st).2.1.val = 0 := by
  cases st with
  | none => rfl
  | some p => obtain ⟨b₀, q⟩ := p; rfl

private theorem finPlan_ret (st : St) : (finPlan st).2.2 = none := by
  cases st with
  | none => rfl
  | some p => obtain ⟨b₀, q⟩ := p; rfl

private theorem walkE_length_le (X j : ℕ) (cs : Cslib.Complexity.DenseSAT.CNF) :
    ∀ (st : St) (Q : ℕ), (walkE X j st Q cs).1.length ≤ 4 * cs.length := by
  induction cs with
  | nil => intro st Q; simp [walkE]
  | cons c cs ih =>
    intro st Q
    simp only [walkE, List.length_append, List.length_cons]
    have h1 := ih (clStep j st c) (Q + 1)
    have hpl : ∀ b, (occPlan st b).1.val + (occPlan st b).2.1.val ≤ 4 := fun b => by
      have := (occPlan st b).1.isLt; have := (occPlan st b).2.1.isLt; omega
    have h2 : (clEdges X Q j st c).length ≤ 4 := by
      unfold clEdges
      split
      · rw [length_planEdges]; exact hpl _
      · simp
    omega

/- One round of the machine: the block of variable `j` and its turning costs. -/
private theorem round_run (φ : Cslib.Complexity.DenseSAT.CNF) (W j P : ℕ) (hj : j < W)
    (hP1 : W + 1 + φ.length ≤ P) (hP2 : base φ W (j + 1) ≤ P)
    (hP3 : (φ.map List.length).sum + φ.length ≤ P) (hP4 : j + 2 ≤ P) (v : Bool) :
    ∃ v', RunLe prog (200 * (P + 1) ^ 3) (cfg .rh v (pre φ W j))
      (cfg .rh v' (pre φ W (j + 1))) := by
  set s₀ := pre φ W j with hs₀
  have r₁ := decr_run_cnt (M := prog) (self := .rh) (ifZero := .f0) (ifPos := .q1) (k := K.Rd)
    (u := ()) rfl v (S := s₀.stk) (n := W - j - 1)
    (by simp only [stk_rd, hs₀, pre]; congr 1; omega)
  rw [upd_rd] at r₁
  have r₂ := copy_run (M := prog) (a := K.Wc) (c := K.Qc) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .q1) (l₂ := .q2) (next := .q3) rfl rfl (by decide) (by decide)
    (by decide) W 0 (Flag.tag true) {s₀ with rd := W - j - 1}.stk rfl rfl rfl
  rw [upd_qc] at r₂
  have r₃ := incr_run_cnt (M := prog) (self := .q3) (next := .wk none) (k := K.Qc) (u := ()) rfl
    (Flag.tag false) (S := {s₀ with rd := W - j - 1, qc := W + 0}.stk) (n := W + 0) rfl
  rw [upd_qc] at r₃
  set s₃ : MS := {s₀ with rd := W - j - 1, qc := W + 0 + 1} with hs₃
  obtain ⟨v₄, r₄⟩ := walk_run j φ none s₃ [] (Flag.tag false) (by simp [hs₃, hs₀, pre]) rfl
  have hjc : s₃.jc = j + 1 := rfl
  have hqc : s₃.qc = W + 1 := rfl
  rw [hjc, hqc] at r₄
  set E₁ := (walkE (j + 1) j none (W + 1) φ).1 with hE₁
  set stF := (walkE (j + 1) j none (W + 1) φ).2 with hstF
  set s₄ : MS := {s₃ with
    a := [], qc := W + 1 + φ.length, dc := s₃.dc + E₁.length,
    f := (ftoks φ (j + 1)).reverse ++ s₃.f, ze := (E₁.flatMap eBits).reverse ++ s₃.ze} with hs₄
  have r₅ := wk_nil_run stF s₄ rfl v₄
  have hn : (finPlan stF).1.val + (finPlan stF).2.1.val ≤ 4 := by
    have := (finPlan stF).1.isLt; have := (finPlan stF).2.1.isLt; omega
  obtain ⟨v₆, r₆⟩ := plan_run _ (finPlan stF) s₄ true rfl rfl
  rw [finPlan_ret] at r₆
  set n := (finPlan stF).1.val + (finPlan stF).2.1.val with hn_def
  have hfin : planEdges s₄.jc s₄.qc (finPlan stF).1.val (finPlan stF).2.1.val =
      finEdges (j + 1) stF := by
    rw [finEdges, finPlan_p, planEdges_zero]
    rfl
  rw [hfin] at r₆
  set s₆ : MS := {s₄ with dc := s₄.dc + n, ze := ((finEdges (j + 1) stF).flatMap eBits).reverse ++
    s₄.ze} with hs₆
  obtain ⟨v₇, r₇⟩ := mvTk_run (self := .mvB) (next := .k0) rfl s₆.f s₆ v₆ rfl
  have hblk := blk_eq_walk φ W j
  rw [← hE₁, ← hstF] at hblk
  have hD : s₆.dc = (blk φ W j).length := by
    rw [hblk, List.length_append]
    have := finPlan_p stF
    simp only [hs₆, hs₄, hs₃, hs₀, pre, finEdges, length_planEdges, hn_def]
    omega
  have hbase := base_succ φ W j
  have r₈ := cost_run P {s₆ with f := [], a := s₆.f.reverse ++ s₆.a} v₇ rfl rfl rfl rfl rfl
    (by simp only [hs₆, hs₄, hs₃, hs₀, pre]; omega)
    (by simp only [hs₆, hs₄, hs₃, hs₀, pre]; omega)
    (by simp only; rw [hD]; omega)
  have h := (r₁.le le_rfl).trans ((r₂.le le_rfl).trans ((r₃.le le_rfl).trans (r₄.trans
    ((r₅.le le_rfl).trans (r₆.trans ((r₇.le le_rfl).trans r₈))))))
  refine ⟨false, ?_⟩
  -- the bound
  have hF : s₆.f.length ≤ P := by
    have := length_ftoks_le φ (j + 1)
    simp only [hs₆, hs₄, hs₃, hs₀, pre, List.append_nil, List.length_reverse]
    omega
  have hblkP : (blk φ W j).length ≤ P := by omega
  have hm : φ.length ≤ P := by omega
  have hsum : (φ.map List.length).sum ≤ P := by omega
  have hw1 : φ.length * (8 * (j + 1) + 8 * (W + 1 + φ.length) + 40) ≤ P * (16 * P + 40) :=
    Nat.mul_le_mul hm (by omega)
  have hw2 : n * (2 * s₄.jc + 2 * s₄.qc + 8) ≤ 4 * (4 * P + 8) :=
    Nat.mul_le_mul hn (by simp only [hs₄, hs₃, hs₀, pre]; omega)
  have hw3 : s₆.dc * (12 * P * P + 30 * P + 20) ≤ P * (12 * P * P + 30 * P + 20) :=
    Nat.mul_le_mul_right _ (by rw [hD]; exact hblkP)
  have hb : 1 + (2 * W + 2 + (1 + (φ.length * (8 * (j + 1) + 8 * (W + 1 + φ.length) + 40) +
      (φ.map List.length).sum + (2 + (n * (2 * s₄.jc + 2 * s₄.qc + 8) + 1 +
        (s₆.f.length + 1 + (s₆.dc * (12 * P * P + 30 * P + 20) + 4 * s₆.dc + s₆.qc + 7))))))) ≤
      200 * (P + 1) ^ 3 := by
    have hq : s₆.qc ≤ P := by simp only [hs₆, hs₄]; omega
    have hdc : s₆.dc ≤ P := by rw [hD]; exact hblkP
    have key : P * (16 * P + 40) + P * (12 * P * P + 30 * P + 20) + 30 * P + 60 ≤
        200 * (P + 1) ^ 3 := by
      ring_nf; omega
    omega
  convert h.mono hb using 2
  rw [hD] at *
  simp only [hs₆, hs₄, hs₃, hs₀, pre, MS.mk.injEq, true_and, and_true, List.append_nil,
    List.reverse_reverse, zero_add]
  refine ⟨by omega, hbase, ?_, ?_⟩
  · rw [Epre, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
      hblk, List.flatMap_append, ← Epre]
    simp only [List.reverse_append, List.append_assoc]
  · rw [Cpre, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
      ← Cpre]
    simp only [List.reverse_append]

/-! ### The output -/

/- The output phase: the vertex count, the edges and the turning costs. -/
private theorem final_run (s : MS) (hrd : s.rd = 0) (ho : s.o = []) (v : Bool) :
    ∃ v' S', RunLe prog (s.zc.length + s.ze.length + s.mc + s.wc + 12) (cfg .rh v s)
      ⟨some .done, v', S'⟩ ∧
      S' K.O = rep cU (s.wc + 1 + s.mc) ++ cN ++ s.ze.reverse ++ cS ++ s.zc.reverse ++ cS := by
  have r₁ := decr_run_zero (M := prog) (self := .rh) (ifZero := .f0) (ifPos := .q1) (k := K.Rd)
    rfl v (S := s.stk) (by simp [hrd])
  have r₂ := emit_run (M := prog) (self := .f0) (next := .f1) (k := K.O) (xs := cS.reverse) rfl
    (Flag.tag false) s.stk
  set S₂ := update s.stk K.O (cS.reverse.reverse ++ s.stk K.O) with hS₂
  obtain ⟨v₃, S₃, r₃, h3a, h3o, h3k⟩ := moveB_run (M := prog) (self := .f1) (next := .f2)
    (a := K.ZC) (b := K.O) (d := some) (g := id) rfl (by decide) s.zc s.zc [] (Flag.tag false)
    S₂ (by simp [hS₂]) (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  have r₄ := emit_run (M := prog) (self := .f2) (next := .f3) (k := K.O) (xs := cS.reverse) rfl
    v₃ S₃
  set S₄ := update S₃ K.O (cS.reverse.reverse ++ S₃ K.O) with hS₄
  obtain ⟨v₅, S₅, r₅, h5a, h5o, h5k⟩ := moveB_run (M := prog) (self := .f3) (next := .f4)
    (a := K.ZE) (b := K.O) (d := some) (g := id) rfl (by decide) s.ze s.ze [] v₃
    S₄ (by simp [hS₄, h3k K.ZE (by decide) (by decide), hS₂]) (by simp [IsBitBlock])
    (by simp [EndsBitBlock])
  have r₆ := emit_run (M := prog) (self := .f4) (next := .f5) (k := K.O) (xs := cN.reverse) rfl
    v₅ S₅
  set S₆ := update S₅ K.O (cN.reverse.reverse ++ S₅ K.O) with hS₆
  have hmc : S₆ K.Mc = cnt () s.mc := by
    simp [hS₆, h5k K.Mc (by decide) (by decide), hS₄, h3k K.Mc (by decide) (by decide), hS₂]
  have r₇ := xferE_run (M := prog) (self := .f5) (next := .f6) (k := K.Mc) (o := K.O) (ys := cU)
    rfl (by decide) () s.mc v₅ S₆ hmc
  set S₇ := update (update S₆ K.Mc []) K.O (rep cU s.mc ++ S₆ K.O) with hS₇
  have hwc : S₇ K.Wc = cnt () s.wc := by
    simp [hS₇, hS₆, h5k K.Wc (by decide) (by decide), hS₄, h3k K.Wc (by decide) (by decide),
      hS₂]
  have r₈ := xferE_run (M := prog) (self := .f6) (next := .f7) (k := K.Wc) (o := K.O) (ys := cU)
    rfl (by decide) () s.wc (Flag.tag false) S₇ hwc
  set S₈ := update (update S₇ K.Wc []) K.O (rep cU s.wc ++ S₇ K.O) with hS₈
  have r₉ := emit_run (M := prog) (self := .f7) (next := .done) (k := K.O) (xs := cU) rfl
    (Flag.tag false) S₈
  refine ⟨_, _, ((r₁.trans (r₂.trans (r₃.trans (r₄.trans (r₅.trans (r₆.trans (r₇.trans
    (r₈.trans r₉)))))))).le ?_), ?_⟩
  · omega
  · simp only [hS₈, hS₇, hS₆, hS₄, hS₂, update_self, h5o, h3o, List.reverse_reverse, List.map_id,
      stk_o, ho, List.append_nil]
    rw [show cU.reverse = cU from rfl, ← List.append_assoc cU, ← rep_succ,
      ← List.append_assoc (rep cU (s.wc + 1)), ← rep_add]
    simp only [List.append_assoc]

private theorem base_mono (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) {j j' : ℕ} (h : j ≤ j') :
    base φ W j ≤ base φ W j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ j' _ ih => rw [base_succ]; omega

/- All rounds. -/
private theorem rounds_run (φ : Cslib.Complexity.DenseSAT.CNF) (W P : ℕ)
    (hP1 : W + 1 + φ.length ≤ P) (hP2 : base φ W W ≤ P)
    (hP3 : (φ.map List.length).sum + φ.length ≤ P) :
    ∀ (k j : ℕ) (v : Bool), j + k = W → ∃ v',
      RunLe prog (k * (200 * (P + 1) ^ 3)) (cfg .rh v (pre φ W j)) (cfg .rh v' (pre φ W W)) := by
  intro k
  induction k with
  | zero =>
    intro j v h
    obtain rfl : j = W := by omega
    exact ⟨v, RunLe.refl _ _⟩
  | succ k ih =>
    intro j v h
    obtain ⟨v₁, h₁⟩ := round_run φ W j P (by omega) hP1 (le_trans (base_mono φ W (by omega)) hP2)
      hP3 (by omega) v
    obtain ⟨v₂, h₂⟩ := ih (j + 1) v₁ (by omega)
    exact ⟨v₂, (h₁.trans h₂).mono (le_of_eq (by ring))⟩

private theorem renderU_append (ts ts' : List Tok) :
    renderU (ts ++ ts') = renderU ts ++ renderU ts' := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [renderU, ih]

private theorem renderU_edges (E : List (ℕ × ℕ)) :
    renderU (E.flatMap fun e => [Tok.num e.1, Tok.num e.2, Tok.itm]) = E.flatMap eBits := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    rw [List.flatMap_cons, renderU_append, ih, List.flatMap_cons]
    simp [renderU, eBits, unum, rep]

private theorem renderU_costs (C : List (ℕ × ℕ × ℕ × ℕ × ℕ)) :
    renderU (C.flatMap fun c => [Tok.num c.1, Tok.num c.2.1, Tok.num c.2.2.1, Tok.itm]) =
      C.flatMap cBits := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [List.flatMap_cons, renderU_append, ih, List.flatMap_cons]
    simp [renderU, cBits, unum, rep]

private theorem renderU_toks (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    renderU (toks φ W) = rep cU (W + 1 + φ.length) ++ cN ++ Epre φ W W ++ cS ++ Cpre φ W W ++
      cS := by
  rw [toks, List.cons_append, List.cons_append, List.append_assoc]
  simp only [renderU]
  rw [renderU_append, renderU_edges, List.cons_append]
  simp only [renderU]
  rw [renderU_append, renderU_costs]
  simp only [renderU, Epre, Cpre, edges, costs, rep, List.append_assoc, List.append_nil]

/-! ### Reading the formula -/

private theorem rd_nil_run (s : MS) (hx : s.x = []) (v : Bool) :
    Run prog 1 (cfg .rd v s) (cfg .dr true s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hx]

private theorem rd_cons_run (s : MS) (b : Bool) (r : List Bool) (hx : s.x = b :: r) (v : Bool) :
    Run prog 1 (cfg .rd v s)
      (cfg (if b then .rd1 else .rd0) b {s with x := r, wc := s.wc + 1}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stk_x, hx, List.head?_cons, Option.isNone_some, id_eq,
    Bool.cond_false, List.tail_cons, Option.getD_some, upd_x]
  simp only [TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> rfl

private theorem rd0_nil_run (s : MS) (hx : s.x = []) (v : Bool) :
    Run prog 1 (cfg .rd0 v s) (cfg .dr true s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hx]

private theorem rd1_nil_run (s : MS) (hx : s.x = []) (v : Bool) :
    Run prog 1 (cfg .rd1 v s) (cfg .dr true s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hx]

private theorem rd0_cons_run (s : MS) (b : Bool) (r : List Bool) (hx : s.x = b :: r) (v : Bool) :
    Run prog 1 (cfg .rd0 v s) (cfg .rd b (if b then
      {s with x := r, wc := s.wc + 1, f := Tk.sl none :: s.f} else
      {s with x := r, wc := s.wc + 1, f := Tk.cl :: s.f, mc := s.mc + 1})) := by
  refine Run.single ?_
  cases b <;>
  · simp only [prog, TM2.stepAux, stk_x, hx, List.head?_cons, Option.isNone_some, id_eq,
      Bool.cond_false, Bool.cond_true, List.tail_cons, Option.getD_some, Bool.false_eq_true,
      ↓reduceIte]
    simp only [TM2.Cfg.mk.injEq, true_and]
    funext k; cases k <;> rfl

private theorem rd1_cons_run (s : MS) (b : Bool) (r : List Bool) (hx : s.x = b :: r) (v : Bool) :
    Run prog 1 (cfg .rd1 v s)
      (cfg .rd b {s with x := r, wc := s.wc + 1, f := Tk.sl (some (!b)) :: s.f}) := by
  refine Run.single ?_
  simp only [prog, TM2.stepAux, stk_x, hx, List.head?_cons, Option.isNone_some, id_eq,
    Bool.cond_false, List.tail_cons, Option.getD_some]
  simp only [TM2.Cfg.mk.injEq, true_and]
  funext k; cases k <;> rfl

private theorem ftoks_snoc (φ₀ : Cslib.Complexity.DenseSAT.CNF)
    (c : Cslib.Complexity.DenseSAT.Clause) :
    (ftoks (φ₀ ++ [c]) 0).reverse = Tk.cl :: (c.map Tk.sl).reverse ++ (ftoks φ₀ 0).reverse := by
  simp [ftoks, List.flatMap_append]

open Cslib.Complexity.DenseSAT in
/- Reading the input two bits at a time. -/
private theorem parse_run :
    ∀ (r : List Bool) (cur : Clause) (φ₀ : CNF) (s : MS) (v : Bool), s.x = r →
    s.f = cur.map Tk.sl ++ (ftoks φ₀ 0).reverse → s.mc = φ₀.length →
      ∃ (v' : Bool) (cur' : Clause), cur'.length ≤ cur.length + r.length ∧
        RunLe prog (r.length + 2) (cfg .rd v s) (cfg .dr v' {s with
          x := [], wc := s.wc + r.length, mc := (φ₀ ++ decodeAux r cur).length,
          f := cur'.map Tk.sl ++ (ftoks (φ₀ ++ decodeAux r cur) 0).reverse})
  | [], cur, φ₀, s, v, hx, hf, hm => by
    refine ⟨true, cur, by simp, ?_⟩
    have h := rd_nil_run s hx v
    have hd : decodeAux [] cur = [] := by cases cur <;> rfl
    convert h.le (show 1 ≤ [].length + 2 by simp) using 3
    all_goals simp [hd, hf, hm, hx]
  | [b], cur, φ₀, s, v, hx, hf, hm => by
    refine ⟨true, cur, by simp, ?_⟩
    have h₁ := rd_cons_run s b [] hx v
    have hd : decodeAux [b] cur = [] := by cases b <;> rfl
    cases b
    · have h₂ := rd0_nil_run {s with x := [], wc := s.wc + 1} rfl false
      convert (h₁.trans h₂).le (show 1 + 1 ≤ [false].length + 2 by simp) using 3
      all_goals simp [hd, hf, hm]
    · have h₂ := rd1_nil_run {s with x := [], wc := s.wc + 1} rfl true
      convert (h₁.trans h₂).le (show 1 + 1 ≤ [true].length + 2 by simp) using 3
      all_goals simp [hd, hf, hm]
  | false :: false :: r, cur, φ₀, s, v, hx, hf, hm => by
    have h₁ := rd_cons_run s false (false :: r) hx v
    have h₂ := rd0_cons_run {s with x := false :: r, wc := s.wc + 1} false r rfl false
    simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    obtain ⟨v', cur', hc', h₃⟩ := parse_run r [] (φ₀ ++ [cur.reverse])
      {s with x := r, wc := s.wc + 1 + 1, f := Tk.cl :: s.f, mc := s.mc + 1} false rfl
      (by simp [hf, ftoks_snoc]) (by simp [hm])
    refine ⟨v', cur', by simp at hc' ⊢; omega, ?_⟩
    have hd : decodeAux (false :: false :: r) cur = cur.reverse :: decodeAux r [] := rfl
    convert ((h₁.le le_rfl).trans ((h₂.le le_rfl).trans h₃)).mono
      (show 1 + (1 + (r.length + 2)) ≤ (false :: false :: r).length + 2 by simp; omega) using 3
    all_goals simp +arith [hd, List.append_assoc]
  | false :: true :: r, cur, φ₀, s, v, hx, hf, hm => by
    have h₁ := rd_cons_run s false (true :: r) hx v
    have h₂ := rd0_cons_run {s with x := true :: r, wc := s.wc + 1} true r rfl false
    simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    obtain ⟨v', cur', hc', h₃⟩ := parse_run r (none :: cur) φ₀
      {s with x := r, wc := s.wc + 1 + 1, f := Tk.sl none :: s.f} true rfl
      (by simp [hf]) hm
    refine ⟨v', cur', by simp at hc' ⊢; omega, ?_⟩
    have hd : decodeAux (false :: true :: r) cur = decodeAux r (none :: cur) := rfl
    convert ((h₁.le le_rfl).trans ((h₂.le le_rfl).trans h₃)).mono
      (show 1 + (1 + (r.length + 2)) ≤ (false :: true :: r).length + 2 by simp; omega) using 3
    all_goals simp +arith [hd]
  | true :: b :: r, cur, φ₀, s, v, hx, hf, hm => by
    have h₁ := rd_cons_run s true (b :: r) hx v
    have h₂ := rd1_cons_run {s with x := b :: r, wc := s.wc + 1} b r rfl true
    simp only [↓reduceIte] at h₁
    obtain ⟨v', cur', hc', h₃⟩ := parse_run r (some (!b) :: cur) φ₀
      {s with x := r, wc := s.wc + 1 + 1, f := Tk.sl (some (!b)) :: s.f} b rfl
      (by simp [hf]) hm
    refine ⟨v', cur', by simp at hc' ⊢; omega, ?_⟩
    have hd : decodeAux (true :: b :: r) cur = decodeAux r (some (!b) :: cur) := rfl
    convert ((h₁.le le_rfl).trans ((h₂.le le_rfl).trans h₃)).mono
      (show 1 + (1 + (r.length + 2)) ≤ (true :: b :: r).length + 2 by simp; omega) using 3
    all_goals simp +arith [hd]

private theorem dr_sl_run (o : Option Bool) (s : MS) (F : List Tk) (hF : s.f = Tk.sl o :: F)
    (v : Bool) :
    Run prog 1 (cfg .dr v s) (cfg .dr true {s with f := F}) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, hF, isSl, upd_f]

private theorem dr_end_run (s : MS) (h : isSl s.f.head? = false) (v : Bool) :
    Run prog 1 (cfg .dr v s) (cfg .mvA false s) := by
  refine Run.single ?_
  simp [prog, TM2.stepAux, h]

/- Dropping the slots of a last, unfinished clause. -/
private theorem dr_run (cur : List (Option Bool)) : ∀ (s : MS) (v : Bool) (rest : List Tk),
    s.f = cur.map Tk.sl ++ rest → isSl rest.head? = false →
    Run prog (cur.length + 1) (cfg .dr v s) (cfg .mvA false {s with f := rest}) := by
  induction cur with
  | nil =>
    intro s v rest hF hr
    have hs : ({s with f := rest} : MS) = s := by cases s; simp_all
    rw [hs]
    exact dr_end_run s (by simpa [hF] using hr) v
  | cons o cur ih =>
    intro s v rest hF hr
    have h₁ := dr_sl_run o s (cur.map Tk.sl ++ rest) (by simpa using hF) v
    have h₂ := ih {s with f := cur.map Tk.sl ++ rest} true rest rfl hr
    have := h₁.trans h₂
    rw [show 1 + (cur.length + 1) = (o :: cur).length + 1 by simp; omega] at this
    exact this

private theorem isSl_head_ftoks (φ : Cslib.Complexity.DenseSAT.CNF) :
    isSl (ftoks φ 0).reverse.head? = false := by
  rcases List.eq_nil_or_concat φ with h | ⟨φ₀, c, h⟩
  · simp [h, ftoks, isSl]
  · rw [h, List.concat_eq_append, ftoks_snoc]; rfl

/- The initial state of the machine on the input `x`. -/
private def initS (x : List Bool) : MS where
  x := x
  f := []
  a := []
  wc := 0
  rd := 0
  jc := 0
  mc := 0
  qc := 0
  bc := 0
  dc := 0
  gc := 0
  rc := 0
  ec := 0
  fc := 0
  t := 0
  ze := []
  zc := []
  o := []

private theorem incr_ini_run (s : MS) (v : Bool) :
    Run prog 1 (cfg .ini v s) (cfg .rd v {s with wc := s.wc + 1}) := by
  have := incr_run_cnt (M := prog) (self := .ini) (next := .rd) (k := K.Wc) (u := ()) rfl v
    (S := s.stk) (n := s.wc) rfl
  rwa [upd_wc] at this

private theorem incr_s3_run (s : MS) (v : Bool) :
    Run prog 1 (cfg .s3 v s) (cfg .rh v {s with jc := s.jc + 1}) := by
  have := incr_run_cnt (M := prog) (self := .s3) (next := .rh) (k := K.Jc) (u := ()) rfl v
    (S := s.stk) (n := s.jc) rfl
  rwa [upd_jc] at this

/- From the input to the head of the rounds. -/
private theorem setup_run (x : List Bool) (v : Bool) :
    ∃ v', RunLe prog (5 * x.length + 12 + (ftoks (Cslib.Complexity.DenseSAT.decodeCNF x) 0).length)
      (cfg .ini v (initS x))
      (cfg .rh v' (pre (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1) 0)) := by
  set φ := Cslib.Complexity.DenseSAT.decodeCNF x with hφ
  have r₁ := incr_ini_run (initS x) v
  obtain ⟨v₂, cur, hcur, r₂⟩ := parse_run x [] [] {initS x with wc := 0 + 1} v rfl rfl rfl
  simp only [List.nil_append] at r₂
  rw [← Cslib.Complexity.DenseSAT.decodeCNF, ← hφ] at r₂
  set s₂ : MS := {initS x with
    x := [], wc := 0 + 1 + x.length, mc := φ.length,
    f := cur.map Tk.sl ++ (ftoks φ 0).reverse} with hs₂
  have r₂' : RunLe prog (x.length + 2) (cfg .rd v {initS x with wc := 0 + 1}) (cfg .dr v₂ s₂) :=
    r₂
  have r₃ := dr_run cur s₂ v₂ (ftoks φ 0).reverse rfl (isSl_head_ftoks φ)
  obtain ⟨v₄, r₄⟩ := mvTk_run (self := .mvA) (next := .s1) rfl _ {s₂ with f := (ftoks φ 0).reverse}
    false rfl
  have e₄ : (ftoks φ 0).reverse.reverse ++ ({s₂ with f := (ftoks φ 0).reverse} : MS).a =
      ftoks φ 0 := by simp [hs₂, initS]
  rw [e₄] at r₄
  set s₄ : MS := {s₂ with f := [], a := ftoks φ 0} with hs₄
  have r₅ := copy_run (M := prog) (a := K.Wc) (c := K.Rd) (t := K.T) (ua := ()) (uc := ())
    (ut := ()) (l₁ := .s1) (l₂ := .s2) (next := .s3) rfl rfl (by decide) (by decide)
    (by decide) (0 + 1 + x.length) 0 v₄ s₄.stk rfl rfl rfl
  rw [upd_rd] at r₅
  have r₆ := incr_s3_run {s₄ with rd := 0 + 1 + x.length + 0} (Flag.tag false)
  have h := (r₁.le le_rfl).trans (r₂'.trans ((r₃.le le_rfl).trans ((r₄.le le_rfl).trans
    ((r₅.le le_rfl).trans (r₆.le le_rfl)))))
  have hb : 1 + (x.length + 2 + (cur.length + 1 + ((ftoks φ 0).reverse.length + 1 +
      (2 * (0 + 1 + x.length) + 2 + 1)))) ≤ 5 * x.length + 12 + (ftoks φ 0).length := by
    simp only [List.length_reverse, List.length_nil, zero_add] at hcur ⊢
    omega
  have hfin : ({s₄ with rd := 0 + 1 + x.length + 0, jc := s₄.jc + 1} : MS) =
      pre φ (x.length + 1) 0 := by
    simp only [hs₄, hs₂, initS, pre, MS.mk.injEq, true_and, and_true]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · simp [base]
    · simp [Epre]
    · simp [Cpre]
  rw [hfin] at h
  exact ⟨_, h.mono hb⟩

/-! ### Sizes -/

open Cslib.Complexity.DenseSAT in
private theorem sum_decodeAux_le : ∀ (r : List Bool) (cur : Clause),
    2 * ((decodeAux r cur).map fun c => c.length + 1).sum ≤ r.length + 2 * cur.length
  | false :: false :: r, cur => by
    have := sum_decodeAux_le r []
    simp only [decodeAux, List.map_cons, List.sum_cons, List.length_reverse, List.length_cons,
      List.length_nil] at this ⊢
    omega
  | false :: true :: r, cur => by
    have := sum_decodeAux_le r (none :: cur)
    simp only [decodeAux, List.length_cons] at this ⊢
    omega
  | true :: b :: r, cur => by
    have := sum_decodeAux_le r (some (!b) :: cur)
    simp only [decodeAux, List.length_cons] at this ⊢
    omega
  | [], cur => by simp [decodeAux]
  | [b], cur => by cases b <;> simp [decodeAux]

private theorem sum_length_add_le (x : List Bool) :
    ((Cslib.Complexity.DenseSAT.decodeCNF x).map List.length).sum +
      (Cslib.Complexity.DenseSAT.decodeCNF x).length ≤ x.length := by
  have h := sum_decodeAux_le x []
  have e : ∀ φ : Cslib.Complexity.DenseSAT.CNF,
      (φ.map fun c => c.length + 1).sum = (φ.map List.length).sum + φ.length := by
    intro φ; induction φ with
    | nil => rfl
    | cons c φ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [e] at h
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at h
  unfold Cslib.Complexity.DenseSAT.decodeCNF
  omega

private theorem length_finEdges_le (X : ℕ) (st : St) : (finEdges X st).length ≤ 2 := by
  rw [finEdges, length_planEdges, finPlan_p]
  have := (finPlan st).1.isLt
  omega

private theorem length_blk_le (φ : Cslib.Complexity.DenseSAT.CNF) (W j : ℕ) :
    (blk φ W j).length ≤ 4 * φ.length + 2 := by
  rw [blk_eq_walk, List.length_append]
  have := walkE_length_le (j + 1) j φ none (W + 1)
  have := length_finEdges_le (j + 1) (walkE (j + 1) j none (W + 1) φ).2
  omega

private theorem base_le (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    ∀ j, base φ W j ≤ j * (4 * φ.length + 2) := by
  intro j
  induction j with
  | zero => simp [base]
  | succ j ih => rw [base_succ, Nat.add_one_mul]; have := length_blk_le φ W j; omega

private theorem mem_planEdges {X Q a p : ℕ} {e : ℕ × ℕ} (he : e ∈ planEdges X Q a p) :
    e.1 = X ∧ e.2 ≤ Q := by
  simp only [planEdges, List.mem_append, List.mem_replicate] at he
  rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private theorem mem_walkE (X j : ℕ) (cs : Cslib.Complexity.DenseSAT.CNF) :
    ∀ (st : St) (Q : ℕ) (e : ℕ × ℕ), e ∈ (walkE X j st Q cs).1 → e.1 = X ∧ e.2 < Q + cs.length := by
  induction cs with
  | nil => intro st Q e he; simp [walkE] at he
  | cons c cs ih =>
    intro st Q e he
    simp only [walkE, List.mem_append] at he
    rcases he with he | he
    · unfold clEdges at he
      split at he
      · have := mem_planEdges he; simp only [List.length_cons]; omega
      · simp at he
    · have := ih _ _ e he; simp only [List.length_cons]; omega

private theorem mem_blk_le {φ : Cslib.Complexity.DenseSAT.CNF} {W j : ℕ} {e : ℕ × ℕ}
    (he : e ∈ blk φ W j) : e.1 = j + 1 ∧ e.2 ≤ W + φ.length := by
  rw [blk_eq_walk, List.mem_append] at he
  rcases he with he | he
  · have := mem_walkE (j + 1) j φ none (W + 1) e he; omega
  · have := mem_planEdges he; omega

private theorem length_unum (k : ℕ) : (unum k).length = 3 * k + 3 := by
  simp [unum, rep, cU, cN, List.length_flatten, List.sum_replicate]; ring

private theorem length_eBits (e : ℕ × ℕ) : (eBits e).length = 3 * e.1 + 3 * e.2 + 8 := by
  simp only [eBits, List.length_append, length_unum, cI, List.length_cons, List.length_nil]; ring

private theorem length_cBits (c : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (cBits c).length = 3 * c.1 + 3 * c.2.1 + 3 * c.2.2.1 + 11 := by
  simp only [cBits, List.length_append, length_unum, cI, List.length_cons, List.length_nil]; ring

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    rw [Nat.add_one_mul]; omega

private theorem length_edges (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    (edges φ W).length = base φ W W := by
  simp [edges, base, List.length_flatMap]

private theorem length_Epre_le (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    (Epre φ W W).length ≤ base φ W W * (6 * W + 3 * φ.length + 8) := by
  rw [Epre, ← length_edges]
  apply length_flatMap_le
  intro e he
  rw [length_eBits]
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp he
  have := mem_blk_le he
  have := List.mem_range.mp hj
  omega

private theorem mem_costsOf_le {X B D : ℕ} {c : ℕ × ℕ × ℕ × ℕ × ℕ} (hc : c ∈ costsOf X B D) :
    c.1 = X ∧ c.2.1 < B + D ∧ c.2.2.1 < B + D := by
  simp only [costsOf, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨e, he, i, hi, rfl⟩ := hc
  simp only [cntOf] at hi
  refine ⟨rfl, ?_, ?_⟩
  · change B + e < B + D
    split_ifs at hi <;> omega
  · change B + (e + 2 + i) < B + D
    split_ifs at hi <;> omega

private theorem length_costsOf_le (X B D : ℕ) : (costsOf X B D).length ≤ D * D := by
  rw [costsOf]
  refine (length_flatMap_le _ _ D ?_).trans (by simp)
  intro e _
  simp only [List.length_map, List.length_range, cntOf]
  split_ifs <;> omega

private theorem length_costs_le (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    ∀ W', W' ≤ W → ((List.range W').flatMap fun j =>
      costsOf (j + 1) (base φ W j) (blk φ W j).length).length ≤ base φ W W' * base φ W W := by
  intro W' hW'
  induction W' with
  | zero => simp
  | succ W' ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      base_succ, Nat.add_mul]
    have h1 := ih (by omega)
    have h2 := length_costsOf_le (W' + 1) (base φ W W') (blk φ W W').length
    have h3 : (blk φ W W').length ≤ base φ W W := by
      have := base_mono φ W (show W' + 1 ≤ W by omega); rw [base_succ] at this; omega
    have := Nat.mul_le_mul_left (blk φ W W').length h3
    omega

private theorem length_Cpre_le (φ : Cslib.Complexity.DenseSAT.CNF) (W : ℕ) :
    (Cpre φ W W).length ≤ base φ W W * base φ W W * (3 * W + 6 * base φ W W + 11) := by
  rw [Cpre]
  refine (length_flatMap_le _ _ (3 * W + 6 * base φ W W + 11) ?_).trans
    (Nat.mul_le_mul_right _ (length_costs_le φ W W le_rfl))
  intro c hc
  rw [length_cBits]
  obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
  have hj := List.mem_range.mp hj
  have := mem_costsOf_le hc
  have := base_mono φ W (show j + 1 ≤ W by omega)
  rw [base_succ] at this
  omega

/-! ### The whole machine -/

/- The step bound of the machine on an input of length `n`. -/
private def tBound (n : ℕ) : ℕ := 300 * (10 * (n + 2) ^ 2 + 1) ^ 4

private theorem time_le (x : List Bool) :
    let φ := Cslib.Complexity.DenseSAT.decodeCNF x
    let W := x.length + 1
    5 * x.length + 12 + (ftoks φ 0).length + W * (200 * (10 * (x.length + 2) ^ 2 + 1) ^ 3) +
      ((Cpre φ W W).length + (Epre φ W W).length + φ.length + W + 12) ≤ tBound x.length := by
  intro φ W
  set Q := 10 * (x.length + 2) ^ 2 with hQ
  have hs : (φ.map List.length).sum + φ.length ≤ x.length := sum_length_add_le x
  have hf := length_ftoks_le φ 0
  have hb := base_le φ W W
  have hE := length_Epre_le φ W
  have hC := length_Cpre_le φ W
  have hm : φ.length ≤ x.length := by omega
  have hx : 10 * (x.length + 2) ≤ Q := by
    have := Nat.le_self_pow (show 2 ≠ 0 by norm_num) (x.length + 2)
    omega
  have hbQ : base φ W W ≤ Q := by
    refine hb.trans ?_
    rw [hQ]
    have := Nat.mul_le_mul (show W ≤ x.length + 2 by omega)
      (show 4 * φ.length + 2 ≤ 4 * (x.length + 2) by omega)
    nlinarith
  have hWQ : W ≤ Q := by omega
  set R := Q + 1 with hR
  have hR1 : 1 ≤ R := by omega
  have h12 : R ≤ R ^ 2 := by nlinarith
  have h23 : R ^ 2 ≤ R ^ 3 := by nlinarith
  have h34 : R ^ 3 ≤ R ^ 4 := by nlinarith
  have hEb : (Epre φ W W).length ≤ 17 * R ^ 2 := by
    refine hE.trans ?_
    have := Nat.mul_le_mul hbQ (show 6 * W + 3 * φ.length + 8 ≤ 9 * Q + 8 by omega)
    have key : Q * (9 * Q + 8) ≤ 17 * (Q + 1) ^ 2 := by ring_nf; omega
    rw [hR]; omega
  have hCb : (Cpre φ W W).length ≤ 20 * R ^ 3 := by
    refine hC.trans ?_
    have := Nat.mul_le_mul (Nat.mul_le_mul hbQ hbQ)
      (show 3 * W + 6 * base φ W W + 11 ≤ 9 * Q + 11 by omega)
    have key : Q * Q * (9 * Q + 11) ≤ 20 * (Q + 1) ^ 3 := by ring_nf; omega
    rw [hR]; omega
  have hrd : W * (200 * R ^ 3) ≤ 200 * R ^ 4 := by
    have := Nat.mul_le_mul_right (200 * R ^ 3) (show W ≤ R by omega)
    nlinarith
  rw [tBound, ← hQ, ← hR]
  omega

/- The machine, run on the input `x`, halts within the step bound with the token stream of the
flower instance of the formula of `x` on its output stack. -/
private theorem machine_run (x : List Bool) : ∃ v S', RunLe prog (tBound x.length)
    (cfg .ini false (initS x)) ⟨some .done, v, S'⟩ ∧
    S' K.O = renderU (toks (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1)) := by
  set φ := Cslib.Complexity.DenseSAT.decodeCNF x with hφ
  set W := x.length + 1 with hW
  obtain ⟨v₁, h₁⟩ := setup_run x false
  rw [← hφ, ← hW] at h₁
  have hs : (φ.map List.length).sum + φ.length ≤ x.length := sum_length_add_le x
  have hb := base_le φ W W
  set Q := 10 * (x.length + 2) ^ 2 with hQ
  have hx : 10 * (x.length + 2) ≤ Q := by
    have := Nat.le_self_pow (show 2 ≠ 0 by norm_num) (x.length + 2)
    omega
  have hbQ : base φ W W ≤ Q := by
    refine hb.trans ?_
    rw [hQ]
    have := Nat.mul_le_mul (show W ≤ x.length + 2 by omega)
      (show 4 * φ.length + 2 ≤ 4 * (x.length + 2) by omega)
    nlinarith
  obtain ⟨v₂, h₂⟩ := rounds_run φ W Q (by omega) hbQ (by omega) W 0 v₁ (by omega)
  obtain ⟨v₃, S', h₃, hO⟩ := final_run (pre φ W W) (by simp [pre]) rfl v₂
  refine ⟨v₃, S', (h₁.trans (h₂.trans h₃)).mono ?_, ?_⟩
  · have := time_le x
    simp only [← hφ, ← hW, ← hQ] at this
    simp only [pre, List.length_reverse]
    omega
  · rw [hO, renderU_toks]
    simp [pre, List.append_assoc]

/- The machine as a component of the generic host. -/
private noncomputable abbrev comp : Cslib.Complexity.Host.Comp where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  ks := [.X, .F, .A, .Wc, .Rd, .Jc, .Mc, .Qc, .Bc, .Dc, .Gc, .Rc, .Ec, .Fc, .T, .ZE, .ZC, .O]
  ks_nodup := by decide
  mem_ks := by intro k; cases k <;> decide

private theorem isPolyTime_renderU_toks : ComplexityTheory.IsPolyTime fun x =>
    renderU (toks (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1)) := by
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := comp) (cX := K.X) (cO := K.O)
    (gX := id) (start := Lab.ini) (done := Lab.done) (Equiv.refl Bool) _
    (Polynomial.C 300 * (Polynomial.C 10 * (Polynomial.X + Polynomial.C 2) ^ 2 + 1) ^ 4) rfl ?_
  intro x
  obtain ⟨v, S', h, hO⟩ := machine_run x
  refine ⟨v, S', ?_, ?_⟩
  · have hp : (Polynomial.C 300 * (Polynomial.C 10 * (Polynomial.X + Polynomial.C 2) ^ 2 + 1) ^
        4 : Polynomial ℕ).eval x.length = tBound x.length := by
      simp [tBound]
    rw [hp]
    convert h using 2
    funext k; cases k <;> simp [initS, MS.stk]
  · rw [hO]
    simp

/- **The flower reduction is polynomial-time.** The map sending a bit string `x` to the canonical
encoding of the flower instance of the formula decoded from `x`, with bound `|x| + 1` on the
clause lengths, is polynomial-time. -/
theorem isPolyTime_bitEncode_inst_decodeCNF : ComplexityTheory.IsPolyTime fun x =>
    BitstringEncoding.bitEncode (inst (Cslib.Complexity.DenseSAT.decodeCNF x) (x.length + 1)) :=
  isPolyTime_bitEncode_inst isPolyTime_renderU_toks _ _ fun _ => rfl

end Machine

end SatReduction

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
