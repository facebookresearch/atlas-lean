/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3SetsCorrect
public import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
public import CSLibExt.Computability.Complexity.Karp.CliqueEmit
public import CSLibExt.Computability.Complexity.Karp.TokThen
public import CSLibExt.Computability.Complexity.SatLookup
public import CSLibExt.Computability.Complexity.SatCheck
public import MathlibExt.Computability.TuringMachine.BitOps
public import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# 3SAT to EXACT COVER BY 3-SETS, component 2: the emitter machine

A `TM2` machine that walks the token stack `(toks φ).reverse` of `Cslib.Complexity.SatVerifier`
and pushes the canonical code of `reduceX3CData (encodeCNF φ)` onto the output stack `O`, so that
`O` reads it top-first. The output is pushed from its end:

1. **Validation.** The tokens move, one by one, onto two stacks `F` and `G`, which then hold the
   tokens in reading order. Each clause is checked to have between one and three literals, and
   the counters `Lc`, `Mc` and `Wc` count the occurrences `L`, the clauses `m` and `L - m`. The
   empty formula writes the code of `yesX3C`, a bad clause the code of `noX3C`. Then `G` moves
   back onto the token stack.
2. **Filler triples.** Two nested counter loops over `w < L - m` and `o < L`, from the top down,
   push the codes of `wasteTriple φ w o b`.
3. **Occurrences.** A walk over the token stack meets the occurrences `L - 1, …, 0`. For each one
   its name moves to `A`, a scan of the reading-order copy `F` finds `nextOcc φ o` (the first
   occurrence of the same name after `o`, else the first one), and the codes of the clause triple
   and the two variable triples of `o` are pushed.
4. **The universe.** The code of `q = 2L` is pushed on top.

Each number of a triple is summed in unary on `V` from the counters, then turned into its binary
digits by halving and written with the two levels of self-delimiting framing of the canonical
code.

`EmitX3C.run`: from the start label with `(toks φ).reverse` on `T` and every other stack empty,
the machine reaches its exit label within `400 (n + 1)^3` steps, `n` the number of tokens, with
`EmitX3C.gX φ` on `O`. `EmitX3C.emitter` packages the machine as a tokenize-then-emit emitter,
and `EmitX3C.out_emitter` identifies its output map with `reduceX3C`.

The construction and its proof are derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.EmitX3C

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program Cslib.CookLevin Cslib.Logic.LegacyPL
  Computability Cslib.Complexity.SatVerifier MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

/-! ### The machine -/

-- Stacks of the exact-cover emitter. The token stack `T`, the output `O`, the reading-order copies
-- `F` and `G` of the tokens, the scan side `E`, the current name `A`, the comparison scratch stacks
-- `X` and `Y`, the counters `Lc`, `Mc`, `Wc`, `Ow`, `Oc`, `Cc`, `Nx`, `P`, `R` and `Fb`, the loop
-- indices `Wd` and `Od`, the accumulator `V`, the halving stack `H`, the digit stack `Bt` and the
-- copy scratch `Tmp`.
inductive K | T | O | F | G | E | A | X | Y | Lc | Mc | Wc | Wd | Ow | Od | Oc | Cc | Nx | P | R
  | Fb | V | H | Bt | Tmp
  deriving DecidableEq

-- The stacks, listed.
instance K.instFintypeEnumFix : Fintype K where
  elems := ⟨↑[K.T, .O, .F, .G, .E, .A, .X, .Y, .Lc, .Mc, .Wc, .Wd, .Ow, .Od, .Oc, .Cc, .Nx, .P, .R,
    .Fb, .V, .H, .Bt, .Tmp], by decide⟩
  complete := fun x => by cases x <;> decide

-- Stack alphabets of the exact-cover emitter. The output stack holds Booleans and every other stack
-- holds token symbols; the counters hold copies of the clause marker.
@[reducible] def Γ : K → Type
  | .O => Bool
  | _ => Sym

-- Kinds of triples. The clause triple of an occurrence of polarity `p`, the two variable triples,
-- and the filler triples for a value `b`.
inductive Tk | cl (p : Bool) | vt | vf | ws (b : Bool)
  deriving DecidableEq

-- The triple kinds, listed.
def Tk.all : List Tk := [.cl false, .cl true, .vt, .vf, .ws false, .ws true]

theorem Tk.mem_all (t : Tk) : t ∈ Tk.all := by cases t <;> (try rename_i b; cases b) <;> decide

-- The triple kinds, listed.
instance Tk.instFintypeEnumFix : Fintype Tk := Fintype.ofList Tk.all Tk.mem_all

-- Counters a triple's numbers are summed from.
inductive Ctr | Lc | Mc | Cc | Oc | Nx | Wc | Ow
  deriving DecidableEq

-- The counters, listed.
instance Ctr.instFintypeEnumFix : Fintype Ctr where
  elems := ⟨↑[Ctr.Lc, .Mc, .Cc, .Oc, .Nx, .Wc, .Ow], by decide⟩
  complete := fun x => by cases x <;> decide

-- The stack of a counter.
def Ctr.k : Ctr → K
  | .Lc => .Lc | .Mc => .Mc | .Cc => .Cc | .Oc => .Oc | .Nx => .Nx | .Wc => .Wc | .Ow => .Ow

-- The unit symbol of a counter, the clause marker.
def Ctr.u : ∀ c : Ctr, Γ c.k
  | .Lc => Sym.cl | .Mc => Sym.cl | .Cc => Sym.cl | .Oc => Sym.cl | .Nx => Sym.cl
  | .Wc => Sym.cl | .Ow => Sym.cl

-- Recipes of the numbers of a triple. The number in position `j` of a triple of kind `t` is the sum
-- of the counters listed, plus one when `rcc t j` holds. With `L`, `m`, `c`, `o`, `n`, `w` the
-- values of `Lc`, `Mc`, `Cc`, `Oc`, `Nx`, `Wc` (and `o` the value of `Ow` for fillers), the triples
-- are `[L + c, 3L + c, 4L + 2o + p]`, `[n, 2L + o, 4L + 2o]`, `[o, 2L + o, 4L + 2o + 1]` and `[L +
-- m + w, 3L + m + w, 4L + 2o + b]`.
def rcp : Tk → Fin 3 → List Ctr
  | .cl _, 0 => [.Lc, .Cc]
  | .cl _, 1 => [.Lc, .Lc, .Lc, .Cc]
  | .cl _, 2 => [.Lc, .Lc, .Lc, .Lc, .Oc, .Oc]
  | .vt, 0 => [.Nx]
  | .vt, 1 => [.Lc, .Lc, .Oc]
  | .vt, 2 => [.Lc, .Lc, .Lc, .Lc, .Oc, .Oc]
  | .vf, 0 => [.Oc]
  | .vf, 1 => [.Lc, .Lc, .Oc]
  | .vf, 2 => [.Lc, .Lc, .Lc, .Lc, .Oc, .Oc]
  | .ws _, 0 => [.Lc, .Mc, .Wc]
  | .ws _, 1 => [.Lc, .Lc, .Lc, .Mc, .Wc]
  | .ws _, 2 => [.Lc, .Lc, .Lc, .Lc, .Ow, .Ow]

-- The constant of a recipe: whether one is added.
def rcc : Tk → Fin 3 → Bool
  | .cl p, 2 => p
  | .vf, 2 => true
  | .ws b, 2 => b
  | _, _ => false

-- The counter at a recipe position, with an unused default past the end.
def src (t : Tk) (j : Fin 3) (i : Fin 7) : Ctr := (rcp t j).getD i .Lc

-- The next recipe position, capped at `6`.
def Fin7.nx (i : Fin 7) : Fin 7 := ⟨min (i.val + 1) 6, by omega⟩

-- Validation labels.
inductive VLab | start | vlits (k : Fin 4) | vname (k : Fin 4) | yes | bad | mvG
  deriving DecidableEq

-- Labels of the filler loops and the walk set-up.
inductive WLab | wsIA | wsIB | wsH | wsR | wsH2 | wsR2 | wkIA | wkIB | wkIC | wkID
  deriving DecidableEq

-- Walk labels.
inductive KLab | wStart | wLits | wName (p : Bool) | wClrA | wClrN
  deriving DecidableEq

-- Scan labels. The flag `f` records that the fallback was found, and `e` the outcome of a name
-- comparison.
inductive SLab | sIA | sIB | sIC | sc (f : Bool) | sCmp (f : Bool) | sRsA (f e : Bool)
  | sRsF (f e : Bool) | sMv (f e : Bool) | sLit (f e : Bool) | sPart (f e : Bool) | sInc (f : Bool)
  | sFbA | sFbB | sHitA | sHitB | sEndA | sEndB | mvE | sClrP | sClrF | sClrR
  deriving DecidableEq

-- Triple labels: the start of a triple and the recipe steps.
inductive ELab
  | tri (t : Tk) | rc (t : Tk) (j : Fin 3) (i : Fin 7) | cpA (t : Tk) (j : Fin 3) (i : Fin 7)
  | cpB (t : Tk) (j : Fin 3) (i : Fin 7)
  deriving DecidableEq

-- Number-writing labels: halving and writing the digits.
inductive HLab | hv | hv0 | hv1 | hvB | ef | eb
  deriving DecidableEq

-- Labels of the universe and the end.
inductive QLab | qA1 | qB1 | qA2 | qB2 | done
  deriving DecidableEq

-- Labels of the exact-cover emitter. Validation, filler loops and walk set-up, the walk, the scan
-- of an occurrence of polarity `p`, triples, writing a number in context `c`, and the universe.
inductive Lab | v (l : VLab) | w (l : WLab) | k (l : KLab) | s (p : Bool) (l : SLab) | e (l : ELab)
  | h (c : Option (Tk × Fin 3)) (l : HLab) | q (l : QLab)
  deriving DecidableEq

-- The contexts of a number: the triple kind and position, or the universe.
def ctxAll : List (Option (Tk × Fin 3)) :=
  none :: Tk.all.flatMap fun t => (List.finRange 3).map fun j => some (t, j)

theorem mem_ctxAll (c : Option (Tk × Fin 3)) : c ∈ ctxAll := by
  rcases c with _ | ⟨t, j⟩
  · simp [ctxAll]
  · simp only [ctxAll, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      reduceCtorEq, false_or]
    exact ⟨t, Tk.mem_all t, j, rfl⟩

-- The validation labels, listed.
def VLab.all : List VLab :=
  [.start, .yes, .bad, .mvG] ++ (List.finRange 4).map .vlits ++ (List.finRange 4).map .vname

theorem VLab.mem_all (l : VLab) : l ∈ VLab.all := by cases l <;> simp [VLab.all]

-- The loop labels, listed.
def WLab.all : List WLab := [.wsIA, .wsIB, .wsH, .wsR, .wsH2, .wsR2, .wkIA, .wkIB, .wkIC, .wkID]

theorem WLab.mem_all (l : WLab) : l ∈ WLab.all := by cases l <;> simp [WLab.all]

-- The walk labels, listed.
def KLab.all : List KLab := [.wStart, .wLits, .wName false, .wName true, .wClrA, .wClrN]

theorem KLab.mem_all (l : KLab) : l ∈ KLab.all := by
  cases l <;> (try rename_i b; cases b) <;> simp [KLab.all]

-- The scan labels, listed.
def SLab.all : List SLab :=
  [.sIA, .sIB, .sIC, .sFbA, .sFbB, .sHitA, .sHitB, .sEndA, .sEndB, .mvE, .sClrP, .sClrF, .sClrR] ++
    [false, true].flatMap fun f => [.sc f, .sCmp f, .sInc f] ++
      [false, true].flatMap fun e => [.sRsA f e, .sRsF f e, .sMv f e, .sLit f e, .sPart f e]

theorem SLab.mem_all (l : SLab) : l ∈ SLab.all := by
  cases l <;> (try rename_i b; cases b) <;> (try rename_i b; cases b) <;> simp [SLab.all]

-- The triple labels, listed.
def ELab.all : List ELab :=
  Tk.all.map .tri ++ Tk.all.flatMap fun t => (List.finRange 3).flatMap fun j =>
    (List.finRange 7).flatMap fun i => [.rc t j i, .cpA t j i, .cpB t j i]

theorem ELab.mem_all (l : ELab) : l ∈ ELab.all := by
  cases l with
  | tri t => exact List.mem_append_left _ (List.mem_map_of_mem (Tk.mem_all t))
  | rc t j i => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, Tk.mem_all t,
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_flatMap.2 ⟨i, List.mem_finRange i,
        by simp⟩⟩⟩)
  | cpA t j i => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, Tk.mem_all t,
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_flatMap.2 ⟨i, List.mem_finRange i,
        by simp⟩⟩⟩)
  | cpB t j i => exact List.mem_append_right _ (List.mem_flatMap.2 ⟨t, Tk.mem_all t,
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_flatMap.2 ⟨i, List.mem_finRange i,
        by simp⟩⟩⟩)

-- The number-writing labels, listed.
def HLab.all : List HLab := [.hv, .hv0, .hv1, .hvB, .ef, .eb]

theorem HLab.mem_all (l : HLab) : l ∈ HLab.all := by cases l <;> simp [HLab.all]

-- The last labels, listed.
def QLab.all : List QLab := [.qA1, .qB1, .qA2, .qB2, .done]

theorem QLab.mem_all (l : QLab) : l ∈ QLab.all := by cases l <;> simp [QLab.all]

-- The labels, listed.
def Lab.all : List Lab :=
  VLab.all.map .v ++ WLab.all.map .w ++ KLab.all.map .k ++
    ([false, true].flatMap fun p => SLab.all.map (.s p)) ++ ELab.all.map .e ++
    (ctxAll.flatMap fun c => HLab.all.map (.h c)) ++ QLab.all.map .q

theorem Lab.mem_all (l : Lab) : l ∈ Lab.all := by
  have hb : ∀ b : Bool, b ∈ [false, true] := by decide
  cases l with
  | v l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inl (List.mem_map_of_mem (VLab.mem_all l)))))))
  | w l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr (List.mem_map_of_mem (WLab.mem_all l)))))))
  | k l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_map_of_mem (KLab.mem_all l))))))
  | s p l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr
      (List.mem_flatMap.2 ⟨p, hb p, List.mem_map_of_mem (SLab.mem_all l)⟩))))
  | e l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inl (Or.inr
      (List.mem_map_of_mem (ELab.mem_all l))))
  | h c l => simp only [Lab.all, List.mem_append]; exact Or.inl (Or.inr
      (List.mem_flatMap.2 ⟨c, mem_ctxAll c, List.mem_map_of_mem (HLab.mem_all l)⟩))
  | q l => simp only [Lab.all, List.mem_append]; exact Or.inr (List.mem_map_of_mem (QLab.mem_all l))

-- The labels, listed.
instance Lab.instFintypeEnumFix : Fintype Lab := Fintype.ofList Lab.all Lab.mem_all

-- After a triple. The clause triple is followed by the variable triple for true, that one by the
-- variable triple for false, and that one by the walk clean-up; the filler triple for true is
-- followed by the one for false, and that one by the inner loop head.
def afterTri : Tk → Lab
  | .cl _ => .e (.tri .vt)
  | .vt => .e (.tri .vf)
  | .vf => .k .wClrA
  | .ws true => .e (.tri (.ws false))
  | .ws false => .w .wsH2

-- After a number of a triple. The numbers are written in the order of positions `2`, `1`, `0`;
-- after position `0` the triple is done.
def afterE (t : Tk) (j : Fin 3) : Lab :=
  if j = 2 then .e (.rc t 1 0) else if j = 1 then .e (.rc t 0 0) else afterTri t

-- Whether the top of a stack is a name bit.
def isBitO (o : Option Sym) : Bool := (o.bind Sym.bit?).isSome

-- The exact-cover emitter. See the module documentation for the phases.
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .v .start => .peek .T (fun _ o => o.isNone) <| .branch id (.goto fun _ => .v .yes) <|
      .pop .T (fun s _ => s) <| .push .F (fun _ => Sym.cl) <| .push .G (fun _ => Sym.cl) <|
        .push .Mc (fun _ => Sym.cl) <| .goto fun _ => .v (.vlits 0)
  | .v (.vlits k) => .peek .T (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => if k = 0 then .v .bad else .v .mvG) <|
      .peek .T (fun _ o => o == some .cl) <| .branch id
        (if k = 0 then .goto fun _ => .v .bad else
          .pop .T (fun s _ => s) <| .push .F (fun _ => Sym.cl) <| .push .G (fun _ => Sym.cl) <|
            .push .Mc (fun _ => Sym.cl) <| .goto fun _ => .v (.vlits 0)) <|
      .peek .T (fun _ o => Emit3.isLit o) <| .branch id
        (if k = 3 then .goto fun _ => .v .bad else
          .pop .T (fun _ o => o == some (.lit true)) <| .push .F (fun s => Sym.lit s) <|
            .push .G (fun s => Sym.lit s) <| .push .Lc (fun _ => Sym.cl) <|
            if k = 0 then .goto fun _ => .v (.vname (k + 1))
            else .push .Wc (fun _ => Sym.cl) <| .goto fun _ => .v (.vname (k + 1)))
        (.goto fun _ => .v .bad)
  | .v (.vname k) => .peek .T (fun _ o => isBitO o) <| .branch id
      (.pop .T (fun _ o => o == some (.bit true)) <| .push .F (fun s => Sym.bit s) <|
        .push .G (fun s => Sym.bit s) <| .goto fun _ => .v (.vname k))
      (.goto fun _ => .v (.vlits k))
  | .v .yes => emit .O (bitEncode yesX3C).reverse (.q .done)
  | .v .bad => emit .O (bitEncode noX3C).reverse (.q .done)
  | .v .mvG => .peek .G (fun _ o => o.isNone) <| .branch id (.goto fun _ => .w .wsIA) <|
      .peek .G (fun _ o => o == some .cl) <| .branch id
        (.pop .G (fun s _ => s) <| .push .T (fun _ => Sym.cl) <| .goto fun _ => .v .mvG) <|
      .peek .G (fun _ o => Emit3.isLit o) <| .branch id
        (.pop .G (fun _ o => o == some (.lit true)) <| .push .T (fun s => Sym.lit s) <|
          .goto fun _ => .v .mvG)
        (.pop .G (fun _ o => o == some (.bit true)) <| .push .T (fun s => Sym.bit s) <|
          .goto fun _ => .v .mvG)
  | .w .wsIA => xfer .Lc [⟨.Ow, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.w .wsIA) (.w .wsIB)
  | .w .wsIB => xfer .Tmp [⟨.Lc, Sym.cl⟩] (.w .wsIB) (.w .wsH)
  | .w .wsH => forHead .Wc .Wd Sym.cl (.w .wsH2) (.w .wsR)
  | .w .wsR => xfer .Wd [⟨.Wc, Sym.cl⟩] (.w .wsR) (.w .wkIA)
  | .w .wsH2 => forHead .Ow .Od Sym.cl (.e (.tri (.ws true))) (.w .wsR2)
  | .w .wsR2 => xfer .Od [⟨.Ow, Sym.cl⟩] (.w .wsR2) (.w .wsH)
  | .w .wkIA => xfer .Lc [⟨.Oc, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.w .wkIA) (.w .wkIB)
  | .w .wkIB => xfer .Tmp [⟨.Lc, Sym.cl⟩] (.w .wkIB) (.w .wkIC)
  | .w .wkIC => xfer .Mc [⟨.Cc, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.w .wkIC) (.w .wkID)
  | .w .wkID => xfer .Tmp [⟨.Mc, Sym.cl⟩] (.w .wkID) (.k .wStart)
  | .k .wStart => .peek .T (fun _ o => o.isNone) <| .branch id (.goto fun _ => .q .qA1) <|
      .pop .T (fun s _ => s) <| .pop .Cc (fun s _ => s) <| .goto fun _ => .k .wLits
  | .k .wLits => .peek .T (fun _ o => Emit3.isLit o) <| .branch id
      (.pop .T (fun _ o => o == some (.lit true)) <| .pop .Oc (fun s _ => s) <|
        .goto fun s => .k (.wName s))
      (.goto fun _ => .k .wStart)
  | .k (.wName p) => moveB .T .A Sym.bit? Sym.bit (.k (.wName p)) (.s p .sIA)
  | .k .wClrA => .peek .A (fun _ o => o.isSome) <| .branch id
      (.pop .A (fun s _ => s) <| .goto fun _ => .k .wClrA) (.goto fun _ => .k .wClrN)
  | .k .wClrN => xfer .Nx [] (.k .wClrN) (.k .wLits)
  | .s p .sIA => xfer .Oc [⟨.R, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.s p .sIA) (.s p .sIB)
  | .s p .sIB => xfer .Tmp [⟨.Oc, Sym.cl⟩] (.s p .sIB) (.s p .sIC)
  | .s p .sIC => .push .R (fun _ => Sym.cl) <| .goto fun _ => .s p (.sc false)
  | .s p (.sc f) => .peek .F (fun _ o => o.isNone) <| .branch id (.goto fun _ => .s p .sEndA) <|
      .peek .F (fun _ o => o == some .cl) <| .branch id
        (.pop .F (fun s _ => s) <| .push .E (fun _ => Sym.cl) <| .goto fun _ => .s p (.sc f))
        (.goto fun _ => .s p (.sCmp f))
  | .s p (.sCmp f) => cmpB .A .F .X .Y Sym.bit? Sym.bit? Sym.bit Sym.bit (.s p (.sCmp f))
      (.s p (.sRsA f true)) (.s p (.sRsA f false))
  | .s p (.sRsA f e) => moveB .X .A Sym.bit? Sym.bit (.s p (.sRsA f e)) (.s p (.sRsF f e))
  | .s p (.sRsF f e) => moveB .Y .F Sym.bit? Sym.bit (.s p (.sRsF f e)) (.s p (.sMv f e))
  | .s p (.sMv f e) => moveB .F .E Sym.bit? Sym.bit (.s p (.sMv f e)) (.s p (.sLit f e))
  | .s p (.sLit f e) => .pop .F (fun _ o => o == some (.lit true)) <|
      .push .E (fun s => Sym.lit s) <| .goto fun _ => .s p (.sPart f e)
  | .s p (.sPart f e) => .peek .R (fun _ o => o.isSome) <| .branch id
      (.pop .R (fun s _ => s) <| .goto fun _ => if e && !f then .s p .sFbA else .s p (.sInc f))
      (.goto fun _ => if e then .s p .sHitA else .s p (.sInc f))
  | .s p (.sInc f) => .push .P (fun _ => Sym.cl) <| .goto fun _ => .s p (.sc f)
  | .s p .sFbA => xfer .P [⟨.Fb, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.s p .sFbA) (.s p .sFbB)
  | .s p .sFbB => xfer .Tmp [⟨.P, Sym.cl⟩] (.s p .sFbB) (.s p (.sInc true))
  | .s p .sHitA => xfer .P [⟨.Nx, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.s p .sHitA) (.s p .sHitB)
  | .s p .sHitB => xfer .Tmp [⟨.P, Sym.cl⟩] (.s p .sHitB) (.s p .mvE)
  | .s p .sEndA => xfer .Fb [⟨.Nx, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.s p .sEndA) (.s p .sEndB)
  | .s p .sEndB => xfer .Tmp [⟨.Fb, Sym.cl⟩] (.s p .sEndB) (.s p .mvE)
  | .s p .mvE => .peek .E (fun _ o => o.isNone) <| .branch id (.goto fun _ => .s p .sClrP) <|
      .peek .E (fun _ o => o == some .cl) <| .branch id
        (.pop .E (fun s _ => s) <| .push .F (fun _ => Sym.cl) <| .goto fun _ => .s p .mvE) <|
      .peek .E (fun _ o => Emit3.isLit o) <| .branch id
        (.pop .E (fun _ o => o == some (.lit true)) <| .push .F (fun s => Sym.lit s) <|
          .goto fun _ => .s p .mvE)
        (.pop .E (fun _ o => o == some (.bit true)) <| .push .F (fun s => Sym.bit s) <|
          .goto fun _ => .s p .mvE)
  | .s p .sClrP => xfer .P [] (.s p .sClrP) (.s p .sClrF)
  | .s p .sClrF => xfer .Fb [] (.s p .sClrF) (.s p .sClrR)
  | .s p .sClrR => xfer .R [] (.s p .sClrR) (.e (.tri (.cl p)))
  | .e (.tri t) => .push .O (fun _ => false) <| .goto fun _ => .e (.rc t 2 0)
  | .e (.rc t j i) => if i.val < (rcp t j).length then .goto fun _ => .e (.cpA t j i)
      else if rcc t j then .push .V (fun _ => Sym.cl) <| .goto fun _ => .h (some (t, j)) .hv
      else .goto fun _ => .h (some (t, j)) .hv
  | .e (.cpA t j i) => xfer (src t j i).k [⟨.V, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.e (.cpA t j i))
      (.e (.cpB t j i))
  | .e (.cpB t j i) => xfer .Tmp [⟨(src t j i).k, (src t j i).u⟩] (.e (.cpB t j i))
      (.e (.rc t j (Fin7.nx i)))
  | .h c .hv => .peek .V (fun _ o => o.isNone) <| .branch id (.goto fun _ => .h c .ef)
      (.goto fun _ => .h c .hv0)
  | .h c .hv0 => .pop .V (fun _ o => o.isSome) <| .branch id (.goto fun _ => .h c .hv1)
      (.push .Bt (fun _ => Sym.bit false) <| .goto fun _ => .h c .hvB)
  | .h c .hv1 => .pop .V (fun _ o => o.isSome) <| .branch id
      (.push .H (fun _ => Sym.cl) <| .goto fun _ => .h c .hv0)
      (.push .Bt (fun _ => Sym.bit true) <| .goto fun _ => .h c .hvB)
  | .h c .hvB => xfer .H [⟨.V, Sym.cl⟩] (.h c .hvB) (.h c .hv)
  | .h none .ef => .push .O (fun _ => false) <| .goto fun _ => .h none .eb
  | .h (some c) .ef => .push .O (fun _ => false) <| .push .O (fun _ => true) <|
      .goto fun _ => .h (some c) .eb
  | .h none .eb => .peek .Bt (fun _ o => o.isNone) <| .branch id (.goto fun _ => .q .done) <|
      .pop .Bt (fun _ o => o == some (.bit true)) <| .push .O id <| .push .O (fun _ => true) <|
        .goto fun _ => .h none .eb
  | .h (some c) .eb => .peek .Bt (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => afterE c.1 c.2) <|
      .pop .Bt (fun _ o => o == some (.bit true)) <| .push .O id <| .push .O (fun _ => true) <|
        .push .O (fun _ => true) <| .push .O (fun _ => true) <| .goto fun _ => .h (some c) .eb
  | .q .qA1 => xfer .Lc [⟨.V, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.q .qA1) (.q .qB1)
  | .q .qB1 => xfer .Tmp [⟨.Lc, Sym.cl⟩] (.q .qB1) (.q .qA2)
  | .q .qA2 => xfer .Lc [⟨.V, Sym.cl⟩, ⟨.Tmp, Sym.cl⟩] (.q .qA2) (.q .qB2)
  | .q .qB2 => xfer .Tmp [⟨.Lc, Sym.cl⟩] (.q .qB2) (.h none .hv)
  | .q .done => .halt

/-! ### Writing numbers -/

-- Bits written for a number inside a triple. The self-delimiting code of the binary digits of $e$,
-- with every bit $b$ written as the pair $\mathrm{true}, b$: the code of $e$ as an element of a
-- triple, with the framing of the triple around it.
def ePairs (e : ℕ) : List Bool := (delimit (encodeNat e)).flatMap fun b => [true, b]

theorem flatMap_delimit (l : List Bool) :
    (delimit l).flatMap (fun b => [true, b]) = l.flatMap (fun b => [true, true, true, b]) ++
      [true, false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]

theorem delimit_eq (l : List Bool) : delimit l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]

-- The block of a triple. The canonical code of a list of numbers, self-delimited: the block the
-- canonical code of a list of triples gives each triple.
def blk (s : List ℕ) : List Bool := delimit (bitEncode s)

theorem bitEncode_listNat (s : List ℕ) :
    bitEncode s = s.flatMap fun e => delimit (encodeNat e) := by
  change ((s.map bitEncode).map delimit).flatten = _
  simp [List.flatMap, List.map_map, Function.comp_def]

theorem bitEncode_listList (C : List (List ℕ)) : bitEncode C = C.flatMap blk := by
  change ((C.map bitEncode).map delimit).flatten = _
  simp only [List.flatMap, List.map_map, Function.comp_def]
  rfl

theorem blk_triple (x y z : ℕ) :
    blk [x, y, z] = ePairs x ++ ePairs y ++ ePairs z ++ [false] := by
  simp [blk, bitEncode_listNat, delimit_eq, ePairs, List.flatMap_append]

theorem bitEncode_pair (q : ℕ) (C : List (List ℕ)) :
    bitEncode ((q, C) : ExactCoverBy3SetsInstance) = delimit (encodeNat q) ++ C.flatMap blk := by
  change delimit (bitEncode q) ++ bitEncode C = _
  rw [bitEncode_listList]; rfl

section Halving

variable (c : Option (Tk × Fin 3)) (v : Bool) (S : ∀ k, List (Γ k))

theorem hv_nil (h : S .V = []) : Run prog 1 ⟨some (.h c .hv), v, S⟩ ⟨some (.h c .ef), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem hv_cons (x : Sym) (a : List Sym) (h : S .V = x :: a) :
    Run prog 1 ⟨some (.h c .hv), v, S⟩ ⟨some (.h c .hv0), false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem hv0_nil (h : S .V = []) :
    Run prog 1 ⟨some (.h c .hv0), v, S⟩
      ⟨some (.h c .hvB), false, update S .Bt (.bit false :: S .Bt)⟩ := by
  have hu : update S .V [] = S := by rw [← h, update_eq_self]
  exact Run.single (by simp [prog, TM2.stepAux, h, hu])

theorem hv0_cons (x : Sym) (a : List Sym) (h : S .V = x :: a) :
    Run prog 1 ⟨some (.h c .hv0), v, S⟩ ⟨some (.h c .hv1), true, update S .V a⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem hv1_nil (h : S .V = []) :
    Run prog 1 ⟨some (.h c .hv1), v, S⟩
      ⟨some (.h c .hvB), false, update S .Bt (.bit true :: S .Bt)⟩ := by
  have hu : update S .V [] = S := by rw [← h, update_eq_self]
  exact Run.single (by simp [prog, TM2.stepAux, h, hu])

theorem hv1_cons (x : Sym) (a : List Sym) (h : S .V = x :: a) :
    Run prog 1 ⟨some (.h c .hv1), v, S⟩
      ⟨some (.h c .hv0), true, update (update S .V a) .H (Sym.cl :: S .H)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

end Halving

theorem hv0_run (c : Option (Tk × Fin 3)) :
    ∀ (n : ℕ) (r : Bool) (p : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    S .V = cnt Sym.cl (2 * n + r.toNat) → S .H = cnt Sym.cl p →
    ∃ v' S', Run prog (2 * n + r.toNat + 1) ⟨some (.h c .hv0), v, S⟩ ⟨some (.h c .hvB), v', S'⟩ ∧
      S' .V = [] ∧ S' .H = cnt Sym.cl (p + n) ∧ S' .Bt = .bit r :: S .Bt ∧
      ∀ j, j ≠ .V → j ≠ .H → j ≠ .Bt → S' j = S j
  | 0, false, p, v, S, hV, hH => ⟨_, _, hv0_nil c v S (by simpa using hV), by simpa using hV,
      by simpa using hH, by simp, fun j _ _ h3 => by simp [h3]⟩
  | 0, true, p, v, S, hV, hH => by
      have h₁ := hv0_cons c v S Sym.cl [] (by simpa using hV)
      have h₂ := hv1_nil c true (update S .V []) (by simp)
      exact ⟨_, _, h₁.trans h₂, by simp, by simpa using hH, by simp,
        fun j h1 _ h3 => by simp [h1, h3]⟩
  | n + 1, r, p, v, S, hV, hH => by
      have h₁ := hv0_cons c v S Sym.cl (cnt Sym.cl (2 * n + r.toNat + 1))
        (by rw [hV]; rw [show 2 * (n + 1) + r.toNat = 2 * n + r.toNat + 1 + 1 by ring]; rfl)
      have h₂ := hv1_cons c true (update S .V (cnt Sym.cl (2 * n + r.toNat + 1))) Sym.cl
        (cnt Sym.cl (2 * n + r.toNat)) (by simp; rfl)
      obtain ⟨v', S', h₃, hV', hH', hT', hS'⟩ := hv0_run c n r (p + 1) true
        (update (update (update S .V (cnt Sym.cl (2 * n + r.toNat + 1))) .V
          (cnt Sym.cl (2 * n + r.toNat))) .H (Sym.cl :: update (update S .V
            (cnt Sym.cl (2 * n + r.toNat + 1))) .V (cnt Sym.cl (2 * n + r.toNat)) .H))
        (by simp) (by simp [hH]; rfl)
      refine ⟨v', S', ((h₁.trans h₂).trans h₃).of_eq (by ring), hV',
        by rw [hH']; congr 1; omega, by simp [hT'], fun j h1 h2 h3 => ?_⟩
      rw [hS' j h1 h2 h3]; simp [h1, h2]

-- Halving (exact-cover emitter). From the halving label of a context, with $k$ units on the
-- accumulator `V` and the halving stack `H` empty, the machine reaches the writing label of that
-- context in at most $6k + 1$ steps, with `V` and `H` empty, the binary digits of $k$ (least
-- significant first) pushed onto `Bt` as bit symbols, so that the most significant one is on top,
-- and every other stack unchanged.
theorem hv_run (c : Option (Tk × Fin 3)) (k : ℕ) :
    ∀ (v : Bool) (S : ∀ k, List (Γ k)), S .V = cnt Sym.cl k → S .H = [] →
    ∃ v' S', RunLe prog (6 * k + 1) ⟨some (.h c .hv), v, S⟩ ⟨some (.h c .ef), v', S'⟩ ∧
      S' .V = [] ∧ S' .H = [] ∧ S' .Bt = ((encodeNat k).map Sym.bit).reverse ++ S .Bt ∧
      ∀ j, j ≠ .V → j ≠ .H → j ≠ .Bt → S' j = S j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro v S hV hH
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨_, _, (hv_nil c v S (by simpa using hV)).le (by omega), by simpa using hV, hH,
          by simp [MetaMathlibExt.TM2Recursive.encodeNat_zero], fun _ _ _ _ => rfl⟩
      obtain ⟨n, r, hn, hr⟩ : ∃ n r, n = k / 2 ∧ r = decide (k % 2 = 1) := ⟨_, _, rfl, rfl⟩
      have hkr : k = 2 * n + r.toNat := by
        subst hn hr; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega
      have h₁ := hv_cons c v S Sym.cl (cnt Sym.cl (k - 1))
        (by rw [hV, show k = k - 1 + 1 by omega]; rfl)
      obtain ⟨v₂, S₂, h₂, hV₂, hH₂, hT₂, hS₂⟩ := hv0_run c n r 0 false S (by rw [hV, ← hkr])
        (by simpa using hH)
      have h₃ := xfer_run (M := prog) (self := .h c .hvB) (next := .h c .hv) (k := .H)
        (ps := [⟨.V, Sym.cl⟩]) rfl (single_nodupKeys _) (by simp [List.keys]) Sym.cl n v₂ S₂
        (by simpa using hH₂)
      obtain ⟨v₄, S₄, h₄, hV₄, hH₄, hT₄, hS₄⟩ := ih n (by omega) (Flag.tag false)
        (addU [⟨.V, Sym.cl⟩] n (update S₂ .H []))
        (by rw [addU_single_self, update_of_ne (by decide), hV₂, List.append_nil])
        (by rw [addU_single_ne _ _ _ (by decide), update_self])
      refine ⟨v₄, S₄, ((((h₁.trans h₂).trans h₃).le le_rfl).trans h₄).mono (by omega), hV₄, hH₄,
        ?_, fun j h1 h2 h3 => ?_⟩
      · rw [hT₄, addU_single_ne _ _ _ (by decide), update_of_ne (by decide), hT₂,
          MetaMathlibExt.TM2Recursive.encodeNat_eq_cons (n := k) (by omega), ← hn, ← hr]
        simp
      · rw [hS₄ j h1 h2 h3, addU_single_ne _ _ _ h1, update_of_ne h2, hS₂ j h1 h2 h3]

section Writing

variable (v : Bool) (S : ∀ k, List (Γ k))

theorem ef_some (c : Tk × Fin 3) :
    Run prog 1 ⟨some (.h (some c) .ef), v, S⟩
      ⟨some (.h (some c) .eb), v, update S .O (true :: false :: S .O)⟩ :=
  Run.single (by simp [prog, TM2.stepAux])

theorem eb_some_nil (c : Tk × Fin 3) (h : S .Bt = []) :
    Run prog 1 ⟨some (.h (some c) .eb), v, S⟩ ⟨some (afterE c.1 c.2), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem eb_some_bit (c : Tk × Fin 3) (b : Bool) (t : List Sym) (h : S .Bt = .bit b :: t) :
    Run prog 1 ⟨some (.h (some c) .eb), v, S⟩
      ⟨some (.h (some c) .eb), b, update (update S .Bt t) .O (true :: true :: true :: b :: S .O)⟩ :=
  Run.single (by cases b <;> simp [prog, TM2.stepAux, h])

theorem ef_none :
    Run prog 1 ⟨some (.h none .ef), v, S⟩ ⟨some (.h none .eb), v, update S .O (false :: S .O)⟩ :=
  Run.single (by simp [prog, TM2.stepAux])

theorem eb_none_nil (h : S .Bt = []) :
    Run prog 1 ⟨some (.h none .eb), v, S⟩ ⟨some (.q .done), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem eb_none_bit (b : Bool) (t : List Sym) (h : S .Bt = .bit b :: t) :
    Run prog 1 ⟨some (.h none .eb), v, S⟩
      ⟨some (.h none .eb), b, update (update S .Bt t) .O (true :: b :: S .O)⟩ :=
  Run.single (by cases b <;> simp [prog, TM2.stepAux, h])

end Writing

theorem eb_some_run (c : Tk × Fin 3) :
    ∀ (l : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .Bt = l.map Sym.bit →
    ∃ v' S', Run prog (l.length + 1) ⟨some (.h (some c) .eb), v, S⟩
      ⟨some (afterE c.1 c.2), v', S'⟩ ∧
      S' .O = l.reverse.flatMap (fun b => [true, true, true, b]) ++ S .O ∧ S' .Bt = [] ∧
      ∀ j, j ≠ .Bt → j ≠ .O → S' j = S j
  | [], v, S, hB => ⟨_, _, eb_some_nil v S c (by simpa using hB), by simp, by simpa using hB,
      fun _ _ _ => rfl⟩
  | b :: l, v, S, hB => by
      have h₁ := eb_some_bit v S c b (l.map Sym.bit) (by simpa using hB)
      obtain ⟨v', S', h₂, hO', hB', hS'⟩ := eb_some_run c l b
        (update (update S .Bt (l.map Sym.bit)) .O (true :: true :: true :: b :: S .O)) (by simp)
      refine ⟨v', S', (h₁.trans h₂).of_eq (by simp; omega), by simp [hO'], hB', fun j h1 h2 => ?_⟩
      rw [hS' j h1 h2]; simp [h1, h2]

theorem eb_none_run :
    ∀ (l : List Bool) (v : Bool) (S : ∀ k, List (Γ k)), S .Bt = l.map Sym.bit →
    ∃ v' S', Run prog (l.length + 1) ⟨some (.h none .eb), v, S⟩ ⟨some (.q .done), v', S'⟩ ∧
      S' .O = l.reverse.flatMap (fun b => [true, b]) ++ S .O ∧ S' .Bt = [] ∧
      ∀ j, j ≠ .Bt → j ≠ .O → S' j = S j
  | [], v, S, hB => ⟨_, _, eb_none_nil v S (by simpa using hB), by simp, by simpa using hB,
      fun _ _ _ => rfl⟩
  | b :: l, v, S, hB => by
      have h₁ := eb_none_bit v S b (l.map Sym.bit) (by simpa using hB)
      obtain ⟨v', S', h₂, hO', hB', hS'⟩ := eb_none_run l b
        (update (update S .Bt (l.map Sym.bit)) .O (true :: b :: S .O)) (by simp)
      refine ⟨v', S', (h₁.trans h₂).of_eq (by simp; omega), by simp [hO'], hB', fun j h1 h2 => ?_⟩
      rw [hS' j h1 h2]; simp [h1, h2]

-- Writing one number of a triple. From the halving label of position `j` of a triple of kind `t`,
-- with `V` holding $e$ units and `H`, `Bt` empty, the machine reaches the label after that number
-- in at most $8e + 4$ steps, with `ePairs e` pushed onto the output, `V`, `H`, `Bt` empty, and
-- every other stack unchanged.
theorem num_run (t : Tk) (j : Fin 3) (e : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hV : S .V = cnt Sym.cl e) (hH : S .H = []) (hB : S .Bt = []) :
    ∃ v' S', RunLe prog (8 * e + 4) ⟨some (.h (some (t, j)) .hv), v, S⟩
      ⟨some (afterE t j), v', S'⟩ ∧ S' .O = ePairs e ++ S .O ∧ S' .V = [] ∧ S' .H = [] ∧
      S' .Bt = [] ∧ ∀ k, k ≠ .V → k ≠ .H → k ≠ .Bt → k ≠ .O → S' k = S k := by
  obtain ⟨v₁, S₁, r₁, hV₁, hH₁, hB₁, hS₁⟩ := hv_run (some (t, j)) e v S hV hH
  have r₂ := ef_some v₁ S₁ (t, j)
  obtain ⟨v₃, S₃, r₃, hO₃, hB₃, hS₃⟩ := eb_some_run (t, j) (encodeNat e).reverse v₁
    (update S₁ .O (true :: false :: S₁ .O)) (by simp [hB₁, hB, List.map_reverse])
  have hlen : e.size ≤ e := Nat.size_le.2 Nat.lt_two_pow_self
  refine ⟨v₃, S₃, (r₁.trans ((r₂.trans r₃).le le_rfl)).mono (by simp; omega), ?_, ?_, ?_, hB₃,
    fun k h1 h2 h3 h4 => ?_⟩
  · rw [hO₃, ePairs, flatMap_delimit]; simp [hS₁ .O (by decide) (by decide) (by decide)]
  · rw [hS₃ .V (by decide) (by decide)]; simp [hV₁]
  · rw [hS₃ .H (by decide) (by decide)]; simp [hH₁]
  · rw [hS₃ k h3 h4, update_of_ne h4, hS₁ k h1 h2 h3]

-- Writing the universe size. From the halving label of the universe, with $e$ units on `V` and `H`,
-- `Bt` empty, the machine halts at `done` within $8e + 4$ steps, with the self-delimiting code of
-- the binary digits of $e$ pushed onto the output.
theorem numQ_run (e : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (hV : S .V = cnt Sym.cl e) (hH : S .H = []) (hB : S .Bt = []) :
    ∃ v' S', RunLe prog (8 * e + 4) ⟨some (.h none .hv), v, S⟩ ⟨some (.q .done), v', S'⟩ ∧
      S' .O = delimit (encodeNat e) ++ S .O := by
  obtain ⟨v₁, S₁, r₁, hV₁, hH₁, hB₁, hS₁⟩ := hv_run none e v S hV hH
  have r₂ := ef_none v₁ S₁
  obtain ⟨v₃, S₃, r₃, hO₃, -, -⟩ := eb_none_run (encodeNat e).reverse v₁
    (update S₁ .O (false :: S₁ .O)) (by simp [hB₁, hB, List.map_reverse])
  have hlen : e.size ≤ e := Nat.size_le.2 Nat.lt_two_pow_self
  refine ⟨v₃, S₃, (r₁.trans ((r₂.trans r₃).le le_rfl)).mono (by simp; omega), ?_⟩
  rw [hO₃, delimit_eq]; simp [hS₁ .O (by decide) (by decide) (by decide)]

/-! ### Triples -/

-- The value of a recipe. For values $\nu$ of the counters, the number in position `j` of a triple
-- of kind `t`: the sum of the values of the counters of its recipe, plus one when its constant is
-- set.
def val (ν : Ctr → ℕ) (t : Tk) (j : Fin 3) : ℕ := ((rcp t j).map ν).sum + (rcc t j).toNat

theorem rcp_length_le : ∀ t j, (rcp t j).length ≤ 6 := by decide

theorem Ctr.k_ne_V (c : Ctr) : c.k ≠ .V := by cases c <;> decide

theorem Ctr.k_ne_Tmp (c : Ctr) : c.k ≠ .Tmp := by cases c <;> decide

theorem Ctr.k_ne_H (c : Ctr) : c.k ≠ .H := by cases c <;> decide

theorem Ctr.k_ne_Bt (c : Ctr) : c.k ≠ .Bt := by cases c <;> decide

theorem Ctr.k_ne_O (c : Ctr) : c.k ≠ .O := by cases c <;> decide

section RecipeSteps

variable (v : Bool) (S : ∀ k, List (Γ k))

theorem rc_lt (t : Tk) (j : Fin 3) (i : Fin 7) (h : i.val < (rcp t j).length) :
    Run prog 1 ⟨some (.e (.rc t j i)), v, S⟩ ⟨some (.e (.cpA t j i)), v, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem rc_ge (t : Tk) (j : Fin 3) (i : Fin 7) (h : ¬ i.val < (rcp t j).length) :
    Run prog 1 ⟨some (.e (.rc t j i)), v, S⟩
      ⟨some (.h (some (t, j)) .hv), v, update S .V (cnt Sym.cl (rcc t j).toNat ++ S .V)⟩ := by
  cases hc : rcc t j
  · exact Run.single (by simp [prog, TM2.stepAux, h, hc])
  · exact Run.single (by simp [prog, TM2.stepAux, h, hc])

theorem tri_step (t : Tk) :
    Run prog 1 ⟨some (.e (.tri t)), v, S⟩ ⟨some (.e (.rc t 2 0)), v, update S .O (false :: S .O)⟩ :=
  Run.single (by simp [prog, TM2.stepAux])

end RecipeSteps

theorem cp_run (t : Tk) (j : Fin 3) (i : Fin 7) (m p : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : S (src t j i).k = cnt (src t j i).u m) (hV : S .V = cnt Sym.cl p) (hT : S .Tmp = []) :
    Run prog (2 * m + 2) ⟨some (.e (.cpA t j i)), v, S⟩
      ⟨some (.e (.rc t j (Fin7.nx i))), Flag.tag false, update S .V (cnt Sym.cl (m + p))⟩ :=
  copy_run (M := prog) (l₁ := .e (.cpA t j i)) (l₂ := .e (.cpB t j i)) rfl rfl
    (Ctr.k_ne_V _) (Ctr.k_ne_Tmp _) (by decide) m p v S ha hV hT

theorem rc_loop (ν : Ctr → ℕ) (t : Tk) (j : Fin 3) :
    ∀ n i (hi : i + n = (rcp t j).length) (v : Bool) (S : ∀ k, List (Γ k)),
    (∀ c : Ctr, S c.k = cnt c.u (ν c)) → S .V = cnt Sym.cl (((rcp t j).take i).map ν).sum →
    S .Tmp = [] →
    ∃ v' S', RunLe prog (2 * (((rcp t j).drop i).map ν).sum + 3 * n + 1)
      ⟨some (.e (.rc t j ⟨i, by have := rcp_length_le t j; omega⟩)), v, S⟩
      ⟨some (.h (some (t, j)) .hv), v', S'⟩ ∧
      S' .V = cnt Sym.cl (val ν t j) ∧ ∀ k, k ≠ .V → S' k = S k := by
  intro n
  induction n with
  | zero =>
      intro i hi v S hc hV hT
      have hge : ¬ (⟨i, by have := rcp_length_le t j; omega⟩ : Fin 7).val < (rcp t j).length := by
        simp; omega
      refine ⟨_, _, (rc_ge v S t j _ hge).le (by omega), ?_, fun k hk => by simp [hk]⟩
      simp only [update_self, hV, val, cnt, ← List.replicate_add]
      congr 1
      rw [List.take_of_length_le (by omega)]
      omega
  | succ n ih =>
      intro i hi v S hc hV hT
      have hlt : i < (rcp t j).length := by omega
      have r₁ := rc_lt v S t j ⟨i, by have := rcp_length_le t j; omega⟩ (by simpa using hlt)
      have hsrc : src t j ⟨i, by have := rcp_length_le t j; omega⟩ = (rcp t j)[i] := by
        simp [src, List.getElem?_eq_getElem hlt]
      have r₂ := cp_run t j ⟨i, by have := rcp_length_le t j; omega⟩ (ν (rcp t j)[i])
        (((rcp t j).take i).map ν).sum v S (by rw [hsrc]; exact hc _) hV hT
      have hnx : Fin7.nx ⟨i, by have := rcp_length_le t j; omega⟩ =
          ⟨i + 1, by have := rcp_length_le t j; omega⟩ := by
        have := rcp_length_le t j
        ext; simp [Fin7.nx]; omega
      rw [hnx] at r₂
      obtain ⟨v₃, S₃, r₃, hV₃, hS₃⟩ := ih (i + 1) (by omega) (Flag.tag false)
        (update S .V (cnt Sym.cl (ν (rcp t j)[i] + (((rcp t j).take i).map ν).sum)))
        (fun c => by rw [update_of_ne (Ctr.k_ne_V c)]; exact hc c)
        (by
          rw [update_self, List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          congr 1; omega)
        (by rw [update_of_ne (by decide)]; exact hT)
      refine ⟨v₃, S₃, ((r₁.trans r₂).le le_rfl).trans r₃ |>.mono ?_, hV₃,
        fun k hk => by rw [hS₃ k hk, update_of_ne hk]⟩
      rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.sum_cons]
      omega

-- One number of a triple. From the recipe start of position `j` of a triple of kind `t`, with every
-- counter holding its value under $\nu$ and `V`, `H`, `Bt`, `Tmp` empty, the machine reaches the
-- label after that number within $10 e + 23$ steps, where $e$ is the number, with `ePairs e` pushed
-- onto the output and every other stack unchanged.
theorem elem_run (ν : Ctr → ℕ) (t : Tk) (j : Fin 3) (v : Bool) (S : ∀ k, List (Γ k))
    (hc : ∀ c : Ctr, S c.k = cnt c.u (ν c)) (hV : S .V = []) (hH : S .H = []) (hB : S .Bt = [])
    (hT : S .Tmp = []) :
    ∃ v' S', RunLe prog (10 * val ν t j + 23) ⟨some (.e (.rc t j 0)), v, S⟩
      ⟨some (afterE t j), v', S'⟩ ∧ S' .O = ePairs (val ν t j) ++ S .O ∧
      ∀ k, k ≠ .O → S' k = S k := by
  obtain ⟨v₁, S₁, r₁, hV₁, hS₁⟩ := rc_loop ν t j (rcp t j).length 0 (by omega) v S hc
    (by simp [hV]) hT
  obtain ⟨v₂, S₂, r₂, hO₂, hV₂, hH₂, hB₂, hS₂⟩ := num_run t j (val ν t j) v₁ S₁ hV₁
    (by rw [hS₁ .H (by decide), hH]) (by rw [hS₁ .Bt (by decide), hB])
  have hlen := rcp_length_le t j
  have hsum : ((rcp t j).map ν).sum ≤ val ν t j := by simp [val]
  refine ⟨v₂, S₂, (r₁.trans r₂).mono ?_, ?_, fun k hk => ?_⟩
  · simp only [List.drop_zero]; omega
  · rw [hO₂, hS₁ .O (by decide)]
  · by_cases h1 : k = .V
    · subst h1; rw [hV₂, hV]
    by_cases h2 : k = .H
    · subst h2; rw [hH₂, hH]
    by_cases h3 : k = .Bt
    · subst h3; rw [hB₂, hB]
    rw [hS₂ k h1 h2 h3 hk, hS₁ k h1]

-- A triple. From the start of a triple of kind `t`, with every counter holding its value under
-- $\nu$ and `V`, `H`, `Bt`, `Tmp` empty, the machine reaches the label after the triple within $10
-- (x + y + z) + 70$ steps, where $x, y, z$ are its numbers, with the block of the triple pushed
-- onto the output and every other stack unchanged.
theorem tri_run (ν : Ctr → ℕ) (t : Tk) (v : Bool) (S : ∀ k, List (Γ k))
    (hc : ∀ c : Ctr, S c.k = cnt c.u (ν c)) (hV : S .V = []) (hH : S .H = []) (hB : S .Bt = [])
    (hT : S .Tmp = []) :
    ∃ v' S', RunLe prog (10 * (val ν t 0 + val ν t 1 + val ν t 2) + 70) ⟨some (.e (.tri t)), v, S⟩
      ⟨some (afterTri t), v', S'⟩ ∧
      S' .O = blk [val ν t 0, val ν t 1, val ν t 2] ++ S .O ∧ ∀ k, k ≠ .O → S' k = S k := by
  have r₀ := tri_step v S t
  set S₀ := update S .O (false :: S .O) with hS₀
  have f₀ : ∀ k, k ≠ .O → S₀ k = S k := fun k hk => by rw [hS₀, update_of_ne hk]
  obtain ⟨v₁, S₁, r₁, hO₁, f₁⟩ := elem_run ν t 2 v S₀
    (fun c => by rw [f₀ _ (Ctr.k_ne_O c)]; exact hc c) (by rw [f₀ _ (by decide), hV])
    (by rw [f₀ _ (by decide), hH]) (by rw [f₀ _ (by decide), hB]) (by rw [f₀ _ (by decide), hT])
  have f₁' : ∀ k, k ≠ .O → S₁ k = S k := fun k hk => by rw [f₁ k hk, f₀ k hk]
  obtain ⟨v₂, S₂, r₂, hO₂, f₂⟩ := elem_run ν t 1 v₁ S₁
    (fun c => by rw [f₁' _ (Ctr.k_ne_O c)]; exact hc c) (by rw [f₁' _ (by decide), hV])
    (by rw [f₁' _ (by decide), hH]) (by rw [f₁' _ (by decide), hB]) (by rw [f₁' _ (by decide), hT])
  have f₂' : ∀ k, k ≠ .O → S₂ k = S k := fun k hk => by rw [f₂ k hk, f₁' k hk]
  obtain ⟨v₃, S₃, r₃, hO₃, f₃⟩ := elem_run ν t 0 v₂ S₂
    (fun c => by rw [f₂' _ (Ctr.k_ne_O c)]; exact hc c) (by rw [f₂' _ (by decide), hV])
    (by rw [f₂' _ (by decide), hH]) (by rw [f₂' _ (by decide), hB]) (by rw [f₂' _ (by decide), hT])
  have e2 : afterE t 2 = .e (.rc t 1 0) := by simp [afterE]
  have e1 : afterE t 1 = .e (.rc t 0 0) := by simp [afterE]
  have e0 : afterE t 0 = afterTri t := by simp [afterE]
  rw [e2] at r₁; rw [e1] at r₂; rw [e0] at r₃
  refine ⟨v₃, S₃, (((r₀.le le_rfl).trans r₁).trans (r₂.trans r₃)).mono (by omega), ?_,
    fun k hk => by rw [f₃ k hk, f₂' k hk]⟩
  rw [hO₃, hO₂, hO₁, hS₀, update_self, blk_triple]
  simp

/-! ### The filler triples -/

-- The two filler blocks of a filler and a position. For $L$ occurrences, $m$ clauses, a filler $w$
-- and a position $o$, the blocks of the filler triples $[L + m + w, 3L + m + w, 4L + 2o + b]$ for
-- $b$ false and then true.
def wBlk (L m w o : ℕ) : List Bool :=
  blk [L + m + w, 3 * L + m + w, 4 * L + 2 * o] ++ blk [L + m + w, 3 * L + m + w, 4 * L + 2 * o + 1]

-- The counter values in the filler loops.
def νW (L m w o : ℕ) : Ctr → ℕ
  | .Lc => L | .Mc => m | .Wc => w | .Ow => o | _ => 0

theorem val_ws (L m w o : ℕ) (b : Bool) :
    [val (νW L m w o) (.ws b) 0, val (νW L m w o) (.ws b) 1, val (νW L m w o) (.ws b) 2] =
      [L + m + w, 3 * L + m + w, 4 * L + 2 * o + b.toNat] := by
  simp [val, rcp, rcc, νW]; omega

-- The two filler triples of a filler and a position (exact-cover emitter). From the start of the
-- filler triple for true, with the counters `Lc`, `Mc`, `Wc`, `Ow` holding $L$, $m$, $w$, $o$, the
-- counters `Oc`, `Cc`, `Nx` and the stacks `V`, `H`, `Bt`, `Tmp` empty, the machine reaches the
-- inner loop head within $280 N + 160$ steps, where $L, m, w, o \le N$, with the two filler blocks
-- of $w$ and $o$ pushed onto the output and every other stack unchanged.
theorem wsPair_run (L m w o N : ℕ) (hL : L ≤ N) (hm : m ≤ N) (hw : w ≤ N) (ho : o ≤ N)
    (v : Bool) (S : ∀ k, List (Γ k))
    (hc : ∀ c : Ctr, S c.k = cnt c.u (νW L m w o c)) (hV : S .V = []) (hH : S .H = [])
    (hB : S .Bt = []) (hT : S .Tmp = []) :
    ∃ v' S', RunLe prog (280 * N + 160) ⟨some (.e (.tri (.ws true))), v, S⟩
      ⟨some (.w .wsH2), v', S'⟩ ∧ S' .O = wBlk L m w o ++ S .O ∧ ∀ k, k ≠ .O → S' k = S k := by
  obtain ⟨v₁, S₁, r₁, hO₁, f₁⟩ := tri_run (νW L m w o) (.ws true) v S hc hV hH hB hT
  obtain ⟨v₂, S₂, r₂, hO₂, f₂⟩ := tri_run (νW L m w o) (.ws false) v₁ S₁
    (fun c => by rw [f₁ _ (Ctr.k_ne_O c)]; exact hc c) (by rw [f₁ _ (by decide), hV])
    (by rw [f₁ _ (by decide), hH]) (by rw [f₁ _ (by decide), hB]) (by rw [f₁ _ (by decide), hT])
  have e1 : afterTri (.ws true) = .e (.tri (.ws false)) := rfl
  have e2 : afterTri (.ws false) = .w .wsH2 := rfl
  rw [e1] at r₁; rw [e2] at r₂
  have v1 := val_ws L m w o true
  have v0 := val_ws L m w o false
  simp only [List.cons.injEq, and_true] at v1 v0
  refine ⟨v₂, S₂, (r₁.trans r₂).mono ?_, ?_, fun k hk => by rw [f₂ k hk, f₁ k hk]⟩
  · rw [v1.1, v1.2.1, v1.2.2, v0.1, v0.2.1, v0.2.2]; simp; omega
  · rw [hO₂, hO₁, wBlk, v1.1, v1.2.1, v1.2.2, v0.1, v0.2.1, v0.2.2]; simp

theorem range'_succ_flatMap {β : Type} (f : ℕ → List β) (a i : ℕ) (h : 0 < a) :
    (List.range' (a - 1) (i + 1)).flatMap f = f (a - 1) ++ (List.range' a i).flatMap f := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp [List.range'_succ]

-- The inner filler loop. From the inner loop head with the counters `Lc`, `Mc`, `Wc` holding $L$,
-- $m$, $w$, the counter `Ow` holding $L$, the index `Od`, the counters `Oc`, `Cc`, `Nx` and the
-- stacks `V`, `H`, `Bt`, `Tmp` empty, the machine reaches the outer loop head within $L (280 N +
-- 161) + L + 2$ steps, where $L, m, w \le N$, with the filler blocks of $w$ and the positions $0,
-- \dots, L - 1$ pushed onto the output, `Ow` holding $L$, `Od` empty and every other stack
-- unchanged.
theorem wsInner_run (L m w N : ℕ) (hL : L ≤ N) (hm : m ≤ N) (hw : w ≤ N) (v : Bool)
    (S : ∀ k, List (Γ k)) (hLc : S .Lc = cnt Sym.cl L) (hMc : S .Mc = cnt Sym.cl m)
    (hWc : S .Wc = cnt Sym.cl w) (hOc : S .Oc = []) (hCc : S .Cc = []) (hNx : S .Nx = [])
    (hV : S .V = []) (hH : S .H = []) (hB : S .Bt = []) (hT : S .Tmp = [])
    (hOw : S .Ow = cnt Sym.cl L) (hOd : S .Od = []) :
    ∃ S', RunLe prog (L * (280 * N + 161) + L + 2) ⟨some (.w .wsH2), v, S⟩
      ⟨some (.w .wsH), Flag.tag false, S'⟩ ∧
      S' .O = (List.range L).flatMap (wBlk L m w) ++ S .O ∧ S' .Ow = cnt Sym.cl L ∧
      S' .Od = [] ∧ ∀ k, k ≠ .O → k ≠ .Ow → k ≠ .Od → S' k = S k := by
  set P : ℕ → (∀ k, List (Γ k)) → Prop := fun i S' =>
    S' .O = (List.range' (L - i) i).flatMap (wBlk L m w) ++ S .O ∧
      ∀ k, k ≠ .O → k ≠ .Ow → k ≠ .Od → S' k = S k with hPdef
  have hP : ∀ i S₁ S₂, (∀ k, k ≠ .Ow → k ≠ .Od → S₂ k = S₁ k) → P i S₁ → P i S₂ := by
    intro i S₁ S₂ h ⟨h1, h2⟩
    exact ⟨by rw [h .O (by decide) (by decide), h1],
      fun k k1 k2 k3 => by rw [h k k2 k3, h2 k k1 k2 k3]⟩
  have hbody : ∀ i < L, ∀ S₁ : ∀ k, List (Γ k), S₁ .Ow = cnt Sym.cl (L - 1 - i) →
      S₁ .Od = cnt Sym.cl (i + 1) → P i S₁ → ∃ (v' : Bool) (S₂ : ∀ k, List (Γ k)),
        RunLe prog (280 * N + 160) ⟨some (.e (.tri (.ws true))), Flag.tag true, S₁⟩
          ⟨some (.w .wsH2), v', S₂⟩ ∧ S₂ .Ow = S₁ .Ow ∧ S₂ .Od = S₁ .Od ∧ P (i + 1) S₂ := by
    intro i hi S₁ hOw₁ hOd₁ ⟨hO₁, hS₁⟩
    have hc : ∀ c : Ctr, S₁ c.k = cnt c.u (νW L m w (L - 1 - i) c) := by
      intro c
      cases c
      · change S₁ .Lc = cnt Sym.cl L; rw [hS₁ _ (by decide) (by decide) (by decide), hLc]
      · change S₁ .Mc = cnt Sym.cl m; rw [hS₁ _ (by decide) (by decide) (by decide), hMc]
      · change S₁ .Cc = cnt Sym.cl 0; rw [hS₁ _ (by decide) (by decide) (by decide), hCc]; rfl
      · change S₁ .Oc = cnt Sym.cl 0; rw [hS₁ _ (by decide) (by decide) (by decide), hOc]; rfl
      · change S₁ .Nx = cnt Sym.cl 0; rw [hS₁ _ (by decide) (by decide) (by decide), hNx]; rfl
      · change S₁ .Wc = cnt Sym.cl w; rw [hS₁ _ (by decide) (by decide) (by decide), hWc]
      · change S₁ .Ow = cnt Sym.cl (L - 1 - i); rw [hOw₁]
    obtain ⟨v₂, S₂, r₂, hO₂, f₂⟩ := wsPair_run L m w (L - 1 - i) N hL hm hw (by omega)
      (Flag.tag true) S₁ hc (by rw [hS₁ _ (by decide) (by decide) (by decide), hV])
      (by rw [hS₁ _ (by decide) (by decide) (by decide), hH])
      (by rw [hS₁ _ (by decide) (by decide) (by decide), hB])
      (by rw [hS₁ _ (by decide) (by decide) (by decide), hT])
    refine ⟨v₂, S₂, r₂, f₂ _ (by decide), f₂ _ (by decide), ?_, fun k k1 k2 k3 => ?_⟩
    · rw [hO₂, hO₁, ← List.append_assoc]
      congr 1
      rw [show L - (i + 1) = L - i - 1 by omega, range'_succ_flatMap _ _ _ (by omega),
        show L - i - 1 = L - 1 - i by omega]
    · rw [f₂ k k1, hS₁ k k1 k2 k3]
  obtain ⟨S', r, hOw', hOd', hO', hS'⟩ := forLoop_le (M := prog) (head := .w .wsH2)
    (body := .e (.tri (.ws true))) (rest := .w .wsR2) (next := .w .wsH) (uc := Sym.cl)
    (ucd := Sym.cl) rfl rfl (by decide) L (280 * N + 160) P hP hbody v S hOw hOd
    ⟨by simp, fun _ _ _ _ => rfl⟩
  refine ⟨S', r, ?_, hOw', hOd', hS'⟩
  rw [hO', Nat.sub_self, List.range'_eq_map_range]; simp

-- The filler loops. From the outer loop head with the counters `Lc`, `Mc` holding $L$, $m$, `Wc`
-- holding $W$ and `Ow` holding $L$, the indices `Wd`, `Od`, the counters `Oc`, `Cc`, `Nx` and the
-- stacks `V`, `H`, `Bt`, `Tmp` empty, the machine reaches the walk set-up within the stated number
-- of steps, where $L, m, W \le N$, with the filler blocks of every filler $w < W$ and position $o <
-- L$ pushed onto the output, `Wc` back to $W$, and every stack other than the output, the loop
-- counters and indices unchanged.
theorem wsOuter_run (L m W N : ℕ) (hL : L ≤ N) (hm : m ≤ N) (hW : W ≤ N) (v : Bool)
    (S : ∀ k, List (Γ k)) (hLc : S .Lc = cnt Sym.cl L) (hMc : S .Mc = cnt Sym.cl m)
    (hWc : S .Wc = cnt Sym.cl W) (hWd : S .Wd = []) (hOc : S .Oc = []) (hCc : S .Cc = [])
    (hNx : S .Nx = []) (hV : S .V = []) (hH : S .H = []) (hB : S .Bt = []) (hT : S .Tmp = [])
    (hOw : S .Ow = cnt Sym.cl L) (hOd : S .Od = []) :
    ∃ S', RunLe prog (W * (N * (280 * N + 161) + N + 3) + W + 2) ⟨some (.w .wsH), v, S⟩
      ⟨some (.w .wkIA), Flag.tag false, S'⟩ ∧
      S' .O = (List.range W).flatMap (fun w => (List.range L).flatMap (wBlk L m w)) ++ S .O ∧
      S' .Wc = cnt Sym.cl W ∧ S' .Wd = [] ∧ S' .Ow = cnt Sym.cl L ∧ S' .Od = [] ∧
      ∀ k, k ≠ .O → k ≠ .Wc → k ≠ .Wd → k ≠ .Ow → k ≠ .Od → S' k = S k := by
  set P : ℕ → (∀ k, List (Γ k)) → Prop := fun i S' =>
    S' .O = (List.range' (W - i) i).flatMap (fun w => (List.range L).flatMap (wBlk L m w)) ++
      S .O ∧ S' .Ow = cnt Sym.cl L ∧ S' .Od = [] ∧
      ∀ k, k ≠ .O → k ≠ .Wc → k ≠ .Wd → k ≠ .Ow → k ≠ .Od → S' k = S k with hPdef
  have hP : ∀ i S₁ S₂, (∀ k, k ≠ .Wc → k ≠ .Wd → S₂ k = S₁ k) → P i S₁ → P i S₂ := by
    intro i S₁ S₂ h ⟨h1, h2, h3, h4⟩
    exact ⟨by rw [h .O (by decide) (by decide), h1], by rw [h .Ow (by decide) (by decide), h2],
      by rw [h .Od (by decide) (by decide), h3],
      fun k k1 k2 k3 k4 k5 => by rw [h k k2 k3, h4 k k1 k2 k3 k4 k5]⟩
  have hbody : ∀ i < W, ∀ S₁ : ∀ k, List (Γ k), S₁ .Wc = cnt Sym.cl (W - 1 - i) →
      S₁ .Wd = cnt Sym.cl (i + 1) → P i S₁ → ∃ (v' : Bool) (S₂ : ∀ k, List (Γ k)),
        RunLe prog (N * (280 * N + 161) + N + 2) ⟨some (.w .wsH2), Flag.tag true, S₁⟩
          ⟨some (.w .wsH), v', S₂⟩ ∧ S₂ .Wc = S₁ .Wc ∧ S₂ .Wd = S₁ .Wd ∧ P (i + 1) S₂ := by
    intro i hi S₁ hWc₁ hWd₁ ⟨hO₁, hOw₁, hOd₁, hS₁⟩
    have g : ∀ k, k ≠ .O → k ≠ .Wc → k ≠ .Wd → k ≠ .Ow → k ≠ .Od → S₁ k = S k := hS₁
    obtain ⟨S₂, r₂, hO₂, hOw₂, hOd₂, f₂⟩ := wsInner_run L m (W - 1 - i) N hL hm (by omega)
      (Flag.tag true) S₁ (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hLc]) (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hMc])
      hWc₁ (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hOc])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hCc])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hNx])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hV])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hH])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hB])
      (by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide), hT]) hOw₁ hOd₁
    refine ⟨Flag.tag false, S₂, r₂.mono (by
      have := Nat.mul_le_mul_right (280 * N + 161) hL; omega),
      f₂ _ (by decide) (by decide) (by decide), f₂ _ (by decide) (by decide) (by decide), ?_,
      hOw₂, hOd₂, fun k k1 k2 k3 k4 k5 => ?_⟩
    · rw [hO₂, hO₁, ← List.append_assoc]
      congr 1
      rw [show W - (i + 1) = W - i - 1 by omega, range'_succ_flatMap _ _ _ (by omega),
        show W - i - 1 = W - 1 - i by omega]
    · rw [f₂ k k1 k4 k5, hS₁ k k1 k2 k3 k4 k5]
  obtain ⟨S', r, hWc', hWd', hO', hOw', hOd', hS'⟩ := forLoop_le (M := prog) (head := .w .wsH)
    (body := .w .wsH2) (rest := .w .wsR) (next := .w .wkIA) (uc := Sym.cl) (ucd := Sym.cl) rfl rfl
    (by decide) W (N * (280 * N + 161) + N + 2) P hP hbody v S hWc hWd
    ⟨by simp, hOw, hOd, fun _ _ _ _ _ _ => rfl⟩
  refine ⟨S', r, ?_, hWc', hWd', hOw', hOd', hS'⟩
  rw [hO', Nat.sub_self, List.range'_eq_map_range]; simp

/-! ### The scan for the next occurrence -/

-- Name bits of a variable, least significant first, as bit symbols.
abbrev name (x : ℕ) : List Sym := (encodeNat x).map Sym.bit

-- Tokens of an item in reading order. A literal $(x, p)$ gives the name bits of $x$ and then the
-- polarity marker; a clause end gives the clause marker.
def fTok : Option (ℕ × Bool) → List Sym
  | some l => name l.1 ++ [.lit l.2]
  | none => [.cl]

-- Items of a formula. The literal occurrences clause by clause, each clause followed by a clause
-- end.
def items (φ : CNF) : List (Option (ℕ × Bool)) := φ.flatMap fun C => C.map some ++ [none]

-- Outcome of the scan. For a name $x$, remaining items, a countdown $r$, a position $p$ and an
-- optional fallback: while the countdown is positive, each literal records its position as the
-- fallback if its variable is $x$ and no fallback is recorded yet; once the countdown is zero, the
-- first literal with variable $x$ gives its position; at the end, the fallback (or $0$).
def scanRes (x : ℕ) : List (Option (ℕ × Bool)) → ℕ → ℕ → Option ℕ → ℕ
  | [], _, _, fb => fb.getD 0
  | none :: ds, r, p, fb => scanRes x ds r p fb
  | some l :: ds, r + 1, p, fb =>
      scanRes x ds r (p + 1) (if l.1 = x ∧ fb = none then some p else fb)
  | some l :: ds, 0, p, fb => if l.1 = x then p else scanRes x ds 0 (p + 1) fb

section ScanSteps

variable (p f : Bool) (v : Bool) (S : ∀ k, List (Γ k))

theorem sc_nil (h : S .F = []) :
    Run prog 1 ⟨some (.s p (.sc f)), v, S⟩ ⟨some (.s p .sEndA), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem sc_cl (R : List Sym) (h : S .F = .cl :: R) :
    Run prog 1 ⟨some (.s p (.sc f)), v, S⟩
      ⟨some (.s p (.sc f)), true, update (update S .F R) .E (.cl :: S .E)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem sc_tok (y : Sym) (R : List Sym) (h : S .F = y :: R) (hy : y ≠ .cl) :
    Run prog 1 ⟨some (.s p (.sc f)), v, S⟩ ⟨some (.s p (.sCmp f)), false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h, hy])

theorem sLit_step (e q : Bool) (R : List Sym) (h : S .F = .lit q :: R) :
    Run prog 1 ⟨some (.s p (.sLit f e)), v, S⟩
      ⟨some (.s p (.sPart f e)), q, update (update S .F R) .E (.lit q :: S .E)⟩ :=
  Run.single (by cases q <;> simp [prog, TM2.stepAux, h])

theorem sPart_pos (e : Bool) (R : List Sym) (h : S .R = Sym.cl :: R) :
    Run prog 1 ⟨some (.s p (.sPart f e)), v, S⟩
      ⟨some (if e && !f then .s p .sFbA else .s p (.sInc f)), true, update S .R R⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem sPart_zero (e : Bool) (h : S .R = []) :
    Run prog 1 ⟨some (.s p (.sPart f e)), v, S⟩
      ⟨some (if e then .s p .sHitA else .s p (.sInc f)), false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem sInc_step :
    Run prog 1 ⟨some (.s p (.sInc f)), v, S⟩ ⟨some (.s p (.sc f)), v, update S .P (.cl :: S .P)⟩ :=
  Run.single (by simp [prog, TM2.stepAux])

end ScanSteps

theorem bit_inv (x : Sym) (b : Bool) (h : Sym.bit? x = some b) : Sym.bit b = x := by
  cases x <;> simp_all [Sym.bit?]

-- Comparing the current name with a scanned name. From the comparison label of the scan, with the
-- current name $u$ on `A`, a name $w$ on top of `F` above a list that does not start with a name
-- bit, and `X`, `Y` empty, the machine reaches the move label with outcome $u = w$ within $3|w| +
-- 3$ steps, with every stack as before.
theorem scmp_run (p f : Bool) (u w : List Bool) (R : List Sym) (hR : R.head?.bind Sym.bit? = none)
    (v : Bool) (S : ∀ k, List (Γ k)) (hA : S .A = u.map Sym.bit) (hF : S .F = w.map Sym.bit ++ R)
    (hX : S .X = []) (hY : S .Y = []) :
    ∃ v', RunLe prog (3 * w.length + 3) ⟨some (.s p (.sCmp f)), v, S⟩
      ⟨some (.s p (.sMv f (decide (u = w)))), v', S⟩ := by
  have hd : Distinct4 K.A K.F K.X K.Y :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨cp, v₁, S₁, hcu, hcw, -, r₁, h1A, h1F, h1X, h1Y, h1k⟩ := cmpB_run (M := prog)
    (self := .s p (.sCmp f)) (eqL := .s p (.sRsA f true)) (neL := .s p (.sRsA f false))
    (a := .A) (b := .F) (ta := .X) (tb := .Y) (da := Sym.bit?) (db := Sym.bit?) (ea := Sym.bit)
    (eb := Sym.bit) rfl hd u w (u.map Sym.bit) [] (w.map Sym.bit) R v S (by simp [hA]) hF
    (Lookup.isBitBlock_map u) (Lookup.isBitBlock_map w) rfl hR
  have hl : (if u = w then Lab.s p (.sRsA f true) else Lab.s p (.sRsA f false)) =
      Lab.s p (.sRsA f (decide (u = w))) := by split <;> simp_all
  rw [hl] at r₁
  obtain ⟨v₂, S₂, r₂, h2X, h2A, h2k⟩ := moveB_restore (M := prog)
    (self' := .s p (.sRsA f (decide (u = w)))) (next := .s p (.sRsF f (decide (u = w))))
    (t := .X) (a := .A) (dt := Sym.bit?) (et := Sym.bit) (ga := Sym.bit) (da := Sym.bit?) rfl
    (by decide) (fun _ => rfl) bit_inv u cp (u.map Sym.bit) [] [] v₁ S₁
    (Lookup.isBitBlock_map u) hcu (by simp [h1X, hX]) (by simp [h1A]) rfl
  obtain ⟨v₃, S₃, r₃, h3Y, h3F, h3k⟩ := moveB_restore (M := prog)
    (self' := .s p (.sRsF f (decide (u = w)))) (next := .s p (.sMv f (decide (u = w))))
    (t := .Y) (a := .F) (dt := Sym.bit?) (et := Sym.bit) (ga := Sym.bit) (da := Sym.bit?) rfl
    (by decide) (fun _ => rfl) bit_inv w cp (w.map Sym.bit) R [] v₂ S₂
    (Lookup.isBitBlock_map w) hcw (by rw [h2k .Y (by decide) (by decide), h1Y, hY])
    (by rw [h2k .F (by decide) (by decide), h1F]) rfl
  have hS : S₃ = S := by
    funext k
    by_cases e1 : k = .Y; · subst e1; rw [h3Y, hY]
    by_cases e2 : k = .F; · subst e2; rw [h3F, hF]
    rw [h3k k e1 e2]
    by_cases e3 : k = .X; · subst e3; rw [h2X, hX]
    by_cases e4 : k = .A; · subst e4; rw [h2A, hA, List.append_nil]
    rw [h2k k e3 e4, h1k k e4 e2 e3 e1]
  rw [hS] at r₃
  refine ⟨v₃, ((r₁.trans r₂).trans r₃).le ?_⟩
  have := hcw.length_le
  omega

-- Scanning one literal. From the scan label, with the current name of $x$ on `A`, the tokens of a
-- literal $l$ on top of `F` and `X`, `Y` empty, the machine reaches the counting label with outcome
-- $x = l_1$ within $4|w| + 6$ steps, where $w$ is the name of $l_1$, with the literal's tokens
-- moved from `F` onto `E` (reversed).
theorem item_run (p f : Bool) (x : ℕ) (l : ℕ × Bool) (rest : List Sym) (v : Bool)
    (S : ∀ k, List (Γ k)) (hA : S .A = name x) (hF : S .F = fTok (some l) ++ rest)
    (hX : S .X = []) (hY : S .Y = []) :
    ∃ v', RunLe prog (4 * (encodeNat l.1).length + 6) ⟨some (.s p (.sc f)), v, S⟩
      ⟨some (.s p (.sPart f (decide (x = l.1)))), v',
        update (update S .F rest) .E ((fTok (some l)).reverse ++ S .E)⟩ := by
  have hF' : S .F = (encodeNat l.1).map Sym.bit ++ (.lit l.2 :: rest) := by simp [hF, fTok]
  obtain ⟨y, R, hyR, hy⟩ : ∃ y R, S .F = y :: R ∧ y ≠ .cl := by
    rw [hF']
    cases h : encodeNat l.1 with
    | nil => exact ⟨_, _, rfl, by simp⟩
    | cons b bs => exact ⟨_, _, rfl, by simp⟩
  have r₁ := sc_tok p f v S y R hyR hy
  obtain ⟨v₂, r₂⟩ := scmp_run p f (encodeNat x) (encodeNat l.1) (.lit l.2 :: rest)
    (by simp [Sym.bit?])
    false S hA hF' hX hY
  have he : decide (encodeNat x = encodeNat l.1) = decide (x = l.1) := by
    simp [encodeNat_inj]
  rw [he] at r₂
  obtain ⟨v₃, S₃, r₃, h3F, h3E, h3k⟩ := moveB_run (M := prog)
    (self := .s p (.sMv f (decide (x = l.1)))) (next := .s p (.sLit f (decide (x = l.1))))
    (a := .F) (b := .E) (d := Sym.bit?) (g := Sym.bit) rfl (by decide) (encodeNat l.1)
    ((encodeNat l.1).map Sym.bit) (.lit l.2 :: rest) v₂ S hF' (Lookup.isBitBlock_map _)
    (by simp [EndsBitBlock, Sym.bit?])
  have r₄ := sLit_step p f v₃ S₃ (decide (x = l.1)) l.2 rest h3F
  have hS : update (update S₃ .F rest) .E (.lit l.2 :: S₃ .E) =
      update (update S .F rest) .E ((fTok (some l)).reverse ++ S .E) := by
    funext k
    by_cases e1 : k = .E
    · subst e1; simp [h3E, fTok]
    by_cases e2 : k = .F
    · subst e2; simp
    simp [e1, e2, h3k k e2 e1]
  rw [hS] at r₄
  have r := ((r₁.le le_rfl).trans r₂).trans ((r₃.trans r₄).le le_rfl)
  exact ⟨l.2, r.mono (by omega)⟩

-- The scan for the next occurrence. From the scan label with fallback flag `fb.isSome`, the
-- remaining items' tokens on `F`, the current name of $x$ on `A`, `X`, `Y`, `Nx`, `Tmp` empty and
-- the counters `P`, `R`, `Fb` holding the position, the countdown and the fallback (or $0$), the
-- machine reaches the restoring label within the step bound of the statement, with `Nx` holding the
-- outcome `scanRes`, the scanned prefix of the items moved onto `E` (reversed), `P`, `R`, `Fb`
-- holding some counts, and every other stack unchanged.
theorem scan_run (p : Bool) (x N : ℕ) :
    ∀ (ds : List (Option (ℕ × Bool))) (r pos : ℕ) (fb : Option ℕ) (v : Bool)
      (S : ∀ k, List (Γ k)),
    S .F = ds.flatMap fTok → S .A = name x → S .X = [] → S .Y = [] → S .P = cnt Sym.cl pos →
    S .R = cnt Sym.cl r → S .Fb = cnt Sym.cl (fb.getD 0) → S .Nx = [] → S .Tmp = [] →
    pos + (ds.flatMap fTok).length ≤ N → fb.getD 0 ≤ N →
    ∃ v' S', RunLe prog ((ds.flatMap fTok).length * (2 * N + 14) + 2 * N + 3)
      ⟨some (.s p (.sc fb.isSome)), v, S⟩ ⟨some (.s p .mvE), v', S'⟩ ∧
      S' .Nx = cnt Sym.cl (scanRes x ds r pos fb) ∧
      (∃ ds₁ ds₂, ds = ds₁ ++ ds₂ ∧ S' .F = ds₂.flatMap fTok ∧
        S' .E = (ds₁.flatMap fTok).reverse ++ S .E) ∧
      (∃ a b c : ℕ, S' .P = cnt Sym.cl a ∧ S' .R = cnt Sym.cl b ∧ S' .Fb = cnt Sym.cl c ∧
        a ≤ N ∧ b ≤ r ∧ c ≤ N) ∧
      ∀ k, k ≠ .F → k ≠ .E → k ≠ .P → k ≠ .R → k ≠ .Fb → k ≠ .Nx → S' k = S k := by
  intro ds
  induction ds with
  | nil =>
      intro r pos fb v S hF hA hX hY hP hR hFb hNx hT hb hfb
      have r₁ := sc_nil p fb.isSome v S (by simpa using hF)
      have r₂ := copy_run (M := prog) (l₁ := .s p .sEndA) (l₂ := .s p .sEndB) (next := .s p .mvE)
        (a := .Fb) (c := .Nx) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl
        (by decide) (by decide) (by decide) (fb.getD 0) 0 true S hFb (by simpa using hNx) hT
      refine ⟨_, _, (r₁.trans r₂).le (by omega), by simp [scanRes],
        ⟨[], [], rfl, by simpa using hF, by simp⟩,
        ⟨pos, r, fb.getD 0, hP, hR, hFb, by simpa using hb, le_rfl, hfb⟩,
        fun k h1 h2 h3 h4 h5 h6 => by simp [h6]⟩
  | cons d ds ih =>
      intro r pos fb v S hF hA hX hY hP hR hFb hNx hT hb hfb
      cases d with
      | none =>
          have hlc : ((none :: ds).flatMap fTok).length = (ds.flatMap fTok).length + 1 := by
            rw [List.flatMap_cons, List.length_append]; simp only [fTok, List.length_singleton]
            omega
          have hF' : S .F = .cl :: ds.flatMap fTok := by rw [hF, List.flatMap_cons]; rfl
          have r₁ := sc_cl p fb.isSome v S _ hF'
          set S₁ := update (update S .F (ds.flatMap fTok)) .E (.cl :: S .E) with hS₁
          have g₁ : ∀ k, k ≠ .F → k ≠ .E → S₁ k = S k := fun k h1 h2 => by
            rw [hS₁, update_of_ne h2, update_of_ne h1]
          obtain ⟨v₂, S₂, r₂, hNx₂, ⟨ds₁, ds₂, hds, hF₂, hE₂⟩, hcnt, g₂⟩ := ih r pos fb true S₁
            (by simp [hS₁]) (by rw [g₁ _ (by decide) (by decide), hA])
            (by rw [g₁ _ (by decide) (by decide), hX]) (by rw [g₁ _ (by decide) (by decide), hY])
            (by rw [g₁ _ (by decide) (by decide), hP]) (by rw [g₁ _ (by decide) (by decide), hR])
            (by rw [g₁ _ (by decide) (by decide), hFb]) (by rw [g₁ _ (by decide) (by decide), hNx])
            (by rw [g₁ _ (by decide) (by decide), hT]) (by rw [hlc] at hb; omega) hfb
          refine ⟨v₂, S₂, ((r₁.le le_rfl).trans r₂).mono (by rw [hlc]; nlinarith), ?_,
            ⟨none :: ds₁, ds₂, by simp [hds], hF₂, by simp [hE₂, hS₁, fTok]⟩, hcnt,
            fun k h1 h2 h3 h4 h5 h6 => by rw [g₂ k h1 h2 h3 h4 h5 h6, g₁ k h1 h2]⟩
          simp [hNx₂, scanRes]
      | some l =>
          obtain ⟨v₁, r₁⟩ := item_run p fb.isSome x l (ds.flatMap fTok) v S hA
            (by rw [hF, List.flatMap_cons]) hX hY
          set S₁ := update (update S .F (ds.flatMap fTok)) .E ((fTok (some l)).reverse ++ S .E)
            with hS₁
          have g₁ : ∀ k, k ≠ .F → k ≠ .E → S₁ k = S k := fun k h1 h2 => by
            rw [hS₁, update_of_ne h2, update_of_ne h1]
          have htl : (fTok (some l)).length = (encodeNat l.1).length + 1 := by
            simp only [fTok, List.length_append, List.length_map, List.length_singleton]
          have hls : ((some l :: ds).flatMap fTok).length =
              (encodeNat l.1).length + 1 + (ds.flatMap fTok).length := by
            rw [List.flatMap_cons, List.length_append, htl]
          rw [hls] at hb ⊢
          cases r with
          | succ r =>
              have r₂ := sPart_pos p fb.isSome v₁ S₁ (decide (x = l.1)) (cnt Sym.cl r)
                (by rw [g₁ _ (by decide) (by decide), hR]; rfl)
              set S₂ := update S₁ .R (cnt Sym.cl r) with hS₂
              by_cases hrec : x = l.1 ∧ fb = none
              · obtain ⟨hxl, rfl⟩ := hrec
                have hl : (if decide (x = l.1) && !(none : Option ℕ).isSome then Lab.s p .sFbA
                    else Lab.s p (.sInc (none : Option ℕ).isSome)) = Lab.s p .sFbA := by simp [hxl]
                rw [hl] at r₂
                have r₃ := copy_run (M := prog) (l₁ := .s p .sFbA) (l₂ := .s p .sFbB)
                  (next := .s p (.sInc true)) (a := .P) (c := .Fb) (t := .Tmp) (ua := Sym.cl)
                  (uc := Sym.cl) (ut := Sym.cl) rfl rfl (by decide) (by decide) (by decide) pos 0
                  true S₂ (by rw [hS₂, update_of_ne (by decide), g₁ _ (by decide) (by decide), hP])
                  (by rw [hS₂, update_of_ne (by decide), g₁ _ (by decide) (by decide), hFb]; rfl)
                  (by rw [hS₂, update_of_ne (by decide), g₁ _ (by decide) (by decide), hT])
                set S₃ := update S₂ .Fb (cnt Sym.cl (pos + 0)) with hS₃
                have r₄ := sInc_step p true (Flag.tag false) S₃
                set S₄ := update S₃ .P (.cl :: S₃ .P) with hS₄
                have g₄ : ∀ k, k ≠ .F → k ≠ .E → k ≠ .R → k ≠ .Fb → k ≠ .P → S₄ k = S k :=
                  fun k h1 h2 h3 h4 h5 => by
                    rw [hS₄, update_of_ne h5, hS₃, update_of_ne h4, hS₂, update_of_ne h3,
                      g₁ k h1 h2]
                obtain ⟨v₅, S₅, r₅, hNx₅, ⟨ds₁, ds₂, hds, hF₅, hE₅⟩, hcnt, g₅⟩ :=
                  ih r (pos + 1) (some pos) (Flag.tag false) S₄
                    (by rw [hS₄, update_of_ne (by decide), hS₃, update_of_ne (by decide), hS₂,
                      update_of_ne (by decide), hS₁, update_of_ne (by decide), update_self])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), hA])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), hX])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), hY])
                    (by rw [hS₄, update_self, hS₃, update_of_ne (by decide), hS₂,
                      update_of_ne (by decide), g₁ _ (by decide) (by decide), hP]; rfl)
                    (by rw [hS₄, update_of_ne (by decide), hS₃, update_of_ne (by decide), hS₂,
                      update_self])
                    (by rw [hS₄, update_of_ne (by decide), hS₃, update_self]; simp)
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), hNx])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide) (by decide), hT])
                    (by omega) (by simp; omega)
                have rr := (r₁.trans (((r₂.trans r₃).trans r₄).le le_rfl)).trans r₅
                obtain ⟨a', b', c', h1', h2', h3', h4', h5', h6'⟩ := hcnt
                refine ⟨v₅, S₅, rr.mono ?_, ?_, ⟨some l :: ds₁, ds₂, by simp [hds], hF₅, ?_⟩,
                  ⟨a', b', c', h1', h2', h3', h4', by omega, h6'⟩, fun k h1 h2 h3 h4 h5 h6 => ?_⟩
                · nlinarith
                · rw [hNx₅]; simp [scanRes, hxl]
                · rw [hE₅]; simp [hS₄, hS₃, hS₂, hS₁]
                · rw [g₅ k h1 h2 h3 h4 h5 h6, g₄ k h1 h2 h4 h5 h3]
              · have hl : (if decide (x = l.1) && !fb.isSome then Lab.s p .sFbA
                    else Lab.s p (.sInc fb.isSome)) = Lab.s p (.sInc fb.isSome) := by
                  have : ¬ (x = l.1 ∧ fb.isSome = false) := by
                    rintro ⟨h1, h2⟩; exact hrec ⟨h1, by simpa using h2⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                    ite_eq_right_iff]
                  intro h; exact absurd h this
                rw [hl] at r₂
                have r₄ := sInc_step p fb.isSome true S₂
                set S₄ := update S₂ .P (.cl :: S₂ .P) with hS₄
                have g₄ : ∀ k, k ≠ .F → k ≠ .E → k ≠ .R → k ≠ .P → S₄ k = S k :=
                  fun k h1 h2 h3 h5 => by
                    rw [hS₄, update_of_ne h5, hS₂, update_of_ne h3, g₁ k h1 h2]
                have hfb' : (if l.1 = x ∧ fb = none then some pos else fb) = fb := by
                  rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩; exact absurd ⟨h1.symm, h2⟩ hrec
                obtain ⟨v₅, S₅, r₅, hNx₅, ⟨ds₁, ds₂, hds, hF₅, hE₅⟩, hcnt, g₅⟩ :=
                  ih r (pos + 1) fb true S₄
                    (by rw [hS₄, update_of_ne (by decide), hS₂, update_of_ne (by decide), hS₁,
                      update_of_ne (by decide), update_self])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hA])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hX])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hY])
                    (by rw [hS₄, update_self, hS₂, update_of_ne (by decide),
                      g₁ _ (by decide) (by decide), hP]; rfl)
                    (by rw [hS₄, update_of_ne (by decide), hS₂, update_self])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hFb])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hNx])
                    (by rw [g₄ _ (by decide) (by decide) (by decide) (by decide), hT])
                    (by omega) hfb
                have rr := (r₁.trans ((r₂.trans r₄).le le_rfl)).trans r₅
                obtain ⟨a', b', c', h1', h2', h3', h4', h5', h6'⟩ := hcnt
                refine ⟨v₅, S₅, rr.mono ?_, ?_, ⟨some l :: ds₁, ds₂, by simp [hds], hF₅, ?_⟩,
                  ⟨a', b', c', h1', h2', h3', h4', by omega, h6'⟩, fun k h1 h2 h3 h4 h5 h6 => ?_⟩
                · nlinarith
                · rw [hNx₅]; simp only [scanRes]; rw [hfb']
                · rw [hE₅]; simp [hS₄, hS₂, hS₁]
                · rw [g₅ k h1 h2 h3 h4 h5 h6, g₄ k h1 h2 h4 h3]
          | zero =>
              have r₂ := sPart_zero p fb.isSome v₁ S₁ (decide (x = l.1))
                (by rw [g₁ _ (by decide) (by decide), hR]; rfl)
              by_cases hxl : x = l.1
              · have hl : (if decide (x = l.1) then Lab.s p .sHitA else Lab.s p (.sInc fb.isSome)) =
                    Lab.s p .sHitA := by simp [hxl]
                rw [hl] at r₂
                have r₃ := copy_run (M := prog) (l₁ := .s p .sHitA) (l₂ := .s p .sHitB)
                  (next := .s p .mvE) (a := .P) (c := .Nx) (t := .Tmp) (ua := Sym.cl)
                  (uc := Sym.cl) (ut := Sym.cl) rfl rfl (by decide) (by decide) (by decide) pos 0
                  false S₁ (by rw [g₁ _ (by decide) (by decide), hP])
                  (by rw [g₁ _ (by decide) (by decide), hNx]; rfl)
                  (by rw [g₁ _ (by decide) (by decide), hT])
                have rr := r₁.trans ((r₂.trans r₃).le le_rfl)
                refine ⟨Flag.tag false, update S₁ .Nx (cnt Sym.cl (pos + 0)), rr.mono ?_, ?_,
                  ⟨[some l], ds, rfl, by simp [hS₁], by simp [hS₁]⟩,
                  ⟨pos, 0, fb.getD 0,
                    by rw [update_of_ne (by decide), g₁ .P (by decide) (by decide), hP],
                    by rw [update_of_ne (by decide), g₁ .R (by decide) (by decide), hR],
                    by rw [update_of_ne (by decide), g₁ .Fb (by decide) (by decide), hFb],
                    by omega, le_rfl, hfb⟩,
                  fun k h1 h2 h3 h4 h5 h6 => by simp [h6, g₁ k h1 h2]⟩
                · nlinarith
                · simp [scanRes, hxl]
              · have hl : (if decide (x = l.1) then Lab.s p .sHitA else Lab.s p (.sInc fb.isSome)) =
                    Lab.s p (.sInc fb.isSome) := by simp [hxl]
                rw [hl] at r₂
                have r₄ := sInc_step p fb.isSome false S₁
                set S₄ := update S₁ .P (.cl :: S₁ .P) with hS₄
                have g₄ : ∀ k, k ≠ .F → k ≠ .E → k ≠ .P → S₄ k = S k := fun k h1 h2 h5 => by
                  rw [hS₄, update_of_ne h5, g₁ k h1 h2]
                obtain ⟨v₅, S₅, r₅, hNx₅, ⟨ds₁, ds₂, hds, hF₅, hE₅⟩, hcnt, g₅⟩ :=
                  ih 0 (pos + 1) fb false S₄
                    (by rw [hS₄, update_of_ne (by decide), hS₁, update_of_ne (by decide),
                      update_self])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hA])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hX])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hY])
                    (by rw [hS₄, update_self, g₁ _ (by decide) (by decide), hP]; rfl)
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hR])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hFb])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hNx])
                    (by rw [g₄ _ (by decide) (by decide) (by decide), hT])
                    (by omega) hfb
                have rr := (r₁.trans ((r₂.trans r₄).le le_rfl)).trans r₅
                refine ⟨v₅, S₅, rr.mono ?_, ?_, ⟨some l :: ds₁, ds₂, by simp [hds], hF₅, ?_⟩, hcnt,
                  fun k h1 h2 h3 h4 h5 h6 => ?_⟩
                · nlinarith
                · rw [hNx₅]; simp [scanRes, Ne.symm hxl]
                · rw [hE₅]; simp [hS₄, hS₁]
                · rw [g₅ k h1 h2 h3 h4 h5 h6, g₄ k h1 h2 h3]

/-! ### Moving tokens back -/

-- Tokens that the moves carry: name bits, polarity markers and clause markers.
def isTok : Sym → Bool
  | .bit _ | .lit _ | .cl => true
  | _ => false

theorem isTok_fTok (d : Option (ℕ × Bool)) : ∀ s ∈ fTok d, isTok s = true := by
  cases d with
  | none => simp [fTok, isTok]
  | some l =>
      intro s hs
      simp only [fTok, List.mem_append, List.mem_map, List.mem_singleton] at hs
      rcases hs with ⟨b, -, rfl⟩ | rfl <;> rfl

theorem isTok_flatMap_fTok (ds : List (Option (ℕ × Bool))) :
    ∀ s ∈ ds.flatMap fTok, isTok s = true := by
  intro s hs
  obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 hs
  exact isTok_fTok d s hd

section Moves

variable (v : Bool) (S : ∀ k, List (Γ k))

theorem mvE_nil (p : Bool) (h : S .E = []) :
    Run prog 1 ⟨some (.s p .mvE), v, S⟩ ⟨some (.s p .sClrP), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem mvE_step (p : Bool) (y : Sym) (hy : isTok y = true) (R : List Sym) (h : S .E = y :: R) :
    ∃ v', Run prog 1 ⟨some (.s p .mvE), v, S⟩
      ⟨some (.s p .mvE), v', update (update S .E R) .F (y :: S .F)⟩ := by
  cases y with
  | bit b => exact ⟨b, Run.single (by cases b <;> simp [prog, TM2.stepAux, Emit3.isLit, h])⟩
  | lit q => exact ⟨q, Run.single (by cases q <;> simp [prog, TM2.stepAux, Emit3.isLit, h])⟩
  | cl => exact ⟨true, Run.single (by simp [prog, TM2.stepAux, h])⟩
  | val _ => simp [isTok] at hy
  | dead => simp [isTok] at hy

theorem mvG_nil (h : S .G = []) :
    Run prog 1 ⟨some (.v .mvG), v, S⟩ ⟨some (.w .wsIA), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem mvG_step (y : Sym) (hy : isTok y = true) (R : List Sym) (h : S .G = y :: R) :
    ∃ v', Run prog 1 ⟨some (.v .mvG), v, S⟩
      ⟨some (.v .mvG), v', update (update S .G R) .T (y :: S .T)⟩ := by
  cases y with
  | bit b => exact ⟨b, Run.single (by cases b <;> simp [prog, TM2.stepAux, Emit3.isLit, h])⟩
  | lit q => exact ⟨q, Run.single (by cases q <;> simp [prog, TM2.stepAux, Emit3.isLit, h])⟩
  | cl => exact ⟨true, Run.single (by simp [prog, TM2.stepAux, h])⟩
  | val _ => simp [isTok] at hy
  | dead => simp [isTok] at hy

end Moves

-- Moving the scan side back. From the restoring label of the scan with tokens $L$ on `E`, the
-- machine reaches the clean-up label in exactly $|L| + 1$ steps, with `E` empty, $L$ reversed on
-- top of `F`, and every other stack unchanged.
theorem mvE_run (p : Bool) :
    ∀ (L : List Sym), (∀ s ∈ L, isTok s = true) → ∀ (v : Bool) (S : ∀ k, List (Γ k)),
    S .E = L → ∃ v' S', Run prog (L.length + 1) ⟨some (.s p .mvE), v, S⟩
      ⟨some (.s p .sClrP), v', S'⟩ ∧ S' .E = [] ∧ S' .F = L.reverse ++ S .F ∧
      ∀ k, k ≠ .E → k ≠ .F → S' k = S k := by
  intro L
  induction L with
  | nil => intro _ v S hE; exact ⟨true, S, mvE_nil v S p hE, hE, by simp, fun _ _ _ => rfl⟩
  | cons y L ih =>
      intro hL v S hE
      obtain ⟨v₁, r₁⟩ := mvE_step v S p y (hL y (by simp)) L hE
      obtain ⟨v₂, S₂, r₂, hE₂, hF₂, f₂⟩ := ih (fun s hs => hL s (by simp [hs])) v₁
        (update (update S .E L) .F (y :: S .F)) (by simp)
      refine ⟨v₂, S₂, (r₁.trans r₂).of_eq (by simp; omega), hE₂, by simp [hF₂], fun k h1 h2 => ?_⟩
      rw [f₂ k h1 h2]; simp [h1, h2]

-- Moving the second copy back onto the token stack. From the restoring label of the validation with
-- tokens $L$ on `G`, the machine reaches the filler set-up in exactly $|L| + 1$ steps, with `G`
-- empty, $L$ reversed on top of `T`, and every other stack unchanged.
theorem mvG_run :
    ∀ (L : List Sym), (∀ s ∈ L, isTok s = true) → ∀ (v : Bool) (S : ∀ k, List (Γ k)),
    S .G = L → ∃ v' S', Run prog (L.length + 1) ⟨some (.v .mvG), v, S⟩
      ⟨some (.w .wsIA), v', S'⟩ ∧ S' .G = [] ∧ S' .T = L.reverse ++ S .T ∧
      ∀ k, k ≠ .G → k ≠ .T → S' k = S k := by
  intro L
  induction L with
  | nil => intro _ v S hG; exact ⟨true, S, mvG_nil v S hG, hG, by simp, fun _ _ _ => rfl⟩
  | cons y L ih =>
      intro hL v S hG
      obtain ⟨v₁, r₁⟩ := mvG_step v S y (hL y (by simp)) L hG
      obtain ⟨v₂, S₂, r₂, hG₂, hT₂, f₂⟩ := ih (fun s hs => hL s (by simp [hs])) v₁
        (update (update S .G L) .T (y :: S .T)) (by simp)
      refine ⟨v₂, S₂, (r₁.trans r₂).of_eq (by simp; omega), hG₂, by simp [hT₂], fun k h1 h2 => ?_⟩
      rw [f₂ k h1 h2]; simp [h1, h2]

theorem addU_nil' (i : ℕ) (S : ∀ k, List (Γ k)) : addU ([] : List (Σ k, Γ k)) i S = S := by
  funext k; simp [addU]

-- The whole scan, restored. From the scan start of an occurrence of polarity `p` whose name, that
-- of $x$, lies on `A`, with the counter `Oc` holding $o$, the reading-order copy of the items `ds`
-- on `F`, and `E`, `X`, `Y`, `P`, `R`, `Fb`, `Nx`, `Tmp` empty, the machine reaches the first
-- triple of the occurrence within the step bound of the statement, with `Nx` holding `scanRes x ds
-- (o + 1) 0 none` and every other stack as before.
theorem fullScan_run (p : Bool) (x o N : ℕ) (ds : List (Option (ℕ × Bool))) (v : Bool)
    (S : ∀ k, List (Γ k)) (hF : S .F = ds.flatMap fTok) (hA : S .A = name x) (hE : S .E = [])
    (hX : S .X = []) (hY : S .Y = []) (hP : S .P = []) (hR : S .R = []) (hFb : S .Fb = [])
    (hNx : S .Nx = []) (hT : S .Tmp = []) (hOc : S .Oc = cnt Sym.cl o)
    (hb : (ds.flatMap fTok).length ≤ N) (ho : o + 1 ≤ N) :
    ∃ v' S', RunLe prog (N * (2 * N + 14) + 8 * N + 8) ⟨some (.s p .sIA), v, S⟩
      ⟨some (.e (.tri (.cl p))), v', S'⟩ ∧ S' .Nx = cnt Sym.cl (scanRes x ds (o + 1) 0 none) ∧
      ∀ k, k ≠ .Nx → S' k = S k := by
  have r₁ := copy_run (M := prog) (l₁ := .s p .sIA) (l₂ := .s p .sIB) (next := .s p .sIC)
    (a := .Oc) (c := .R) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl
    (by decide) (by decide) (by decide) o 0 v S hOc (by simpa using hR) hT
  set S₁ := update S .R (cnt Sym.cl (o + 0)) with hS₁
  have r₂ : Run prog 1 ⟨some (.s p .sIC), Flag.tag false, S₁⟩
      ⟨some (.s p (.sc false)), Flag.tag false, update S₁ .R (.cl :: S₁ .R)⟩ :=
    Run.single (by simp [prog, TM2.stepAux])
  set S₂ := update S₁ .R (.cl :: S₁ .R) with hS₂
  have g₂ : ∀ k, k ≠ .R → S₂ k = S k := fun k hk => by
    rw [hS₂, update_of_ne hk, hS₁, update_of_ne hk]
  obtain ⟨v₃, S₃, r₃, hNx₃, hsp, hcnt, g₃⟩ :=
    scan_run p x N ds (o + 1) 0 none (Flag.tag false) S₂ (by rw [g₂ _ (by decide), hF])
      (by rw [g₂ _ (by decide), hA]) (by rw [g₂ _ (by decide), hX]) (by rw [g₂ _ (by decide), hY])
      (by rw [g₂ _ (by decide), hP]; rfl) (by rw [hS₂, update_self, hS₁, update_self]; rfl)
      (by rw [g₂ _ (by decide), hFb]; rfl) (by rw [g₂ _ (by decide), hNx])
      (by rw [g₂ _ (by decide), hT]) (by omega) (by simp)
  obtain ⟨ds₁, ds₂, hds, hF₃, hE₃⟩ := hsp
  obtain ⟨na, nb, nc, hP₃, hR₃, hFb₃, ha, hbb, hc⟩ := hcnt
  obtain ⟨v₄, S₄, r₄, hE₄, hF₄, g₄⟩ := mvE_run p ((ds₁.flatMap fTok).reverse)
    (fun s hs => isTok_flatMap_fTok ds₁ s (by simpa using hs)) v₃ S₃
    (by rw [hE₃, g₂ _ (by decide), hE, List.append_nil])
  have r₅ := xfer_run (M := prog) (self := .s p .sClrP) (next := .s p .sClrF) (k := .P) (ps := [])
    rfl (by simp) (by simp) Sym.cl na v₄ S₄ (by rw [g₄ .P (by decide) (by decide), hP₃])
  have r₆ := xfer_run (M := prog) (self := .s p .sClrF) (next := .s p .sClrR) (k := .Fb) (ps := [])
    rfl (by simp) (by simp) Sym.cl nc (Flag.tag false) (addU [] na (update S₄ .P []))
    (by simp [addU_nil', g₄ .Fb (by decide) (by decide), hFb₃])
  have r₇ := xfer_run (M := prog) (self := .s p .sClrR) (next := .e (.tri (.cl p))) (k := .R)
    (ps := []) rfl (by simp) (by simp) Sym.cl nb (Flag.tag false)
    (addU [] nc (update (addU [] na (update S₄ .P [])) .Fb []))
    (by simp [addU_nil', g₄ .R (by decide) (by decide), hR₃])
  have hcost : (ds.flatMap fTok).length * (2 * N + 14) ≤ N * (2 * N + 14) :=
    Nat.mul_le_mul_right _ hb
  have hsplit : (ds.flatMap fTok).length = (ds₁.flatMap fTok).length +
      (ds₂.flatMap fTok).length := by
    rw [hds, List.flatMap_append, List.length_append]
  refine ⟨Flag.tag false, _, ((((r₁.trans r₂).le le_rfl).trans r₃).trans
    ((((r₄.trans r₅).trans r₆).trans r₇).le le_rfl)).mono ?_, ?_, fun k hk => ?_⟩
  · simp only [List.length_reverse]
    omega
  · simp [addU_nil', g₄ .Nx (by decide) (by decide), hNx₃]
  · simp only [addU_nil']
    by_cases e1 : k = .R
    · subst e1; simp [hR]
    rw [update_of_ne e1]
    by_cases e2 : k = .Fb
    · subst e2; simp [hFb]
    rw [update_of_ne e2]
    by_cases e3 : k = .P
    · subst e3; simp [hP]
    rw [update_of_ne e3]
    by_cases e4 : k = .E
    · subst e4; rw [hE₄, hE]
    by_cases e5 : k = .F
    · subst e5
      rw [hF₄, List.reverse_reverse, hF₃, hF, hds, List.flatMap_append]
    rw [g₄ k e4 e5, g₃ k e5 e4 e3 e1 e2 hk, g₂ k e1]

/-! ### The scan finds the next occurrence -/

-- The scan on the variables alone. As `scanRes`, on the list of the variables of the literals.
def scanV (x : ℕ) : List ℕ → ℕ → ℕ → Option ℕ → ℕ
  | [], _, _, fb => fb.getD 0
  | y :: ys, r + 1, p, fb => scanV x ys r (p + 1) (if y = x ∧ fb = none then some p else fb)
  | y :: ys, 0, p, fb => if y = x then p else scanV x ys 0 (p + 1) fb

theorem scanRes_eq (x : ℕ) : ∀ (ds : List (Option (ℕ × Bool))) (r p : ℕ) (fb : Option ℕ),
    scanRes x ds r p fb = scanV x (ds.filterMap (Option.map Prod.fst)) r p fb
  | [], _, _, _ => rfl
  | none :: ds, r, p, fb => by simp [scanRes, scanRes_eq x ds r p fb]
  | some l :: ds, r + 1, p, fb => by simp [scanRes, scanV, scanRes_eq x ds]
  | some l :: ds, 0, p, fb => by simp [scanRes, scanV, scanRes_eq x ds]

theorem items_filterMap' (φ : CNF) :
    (items φ).filterMap (Option.map Prod.fst) = φ.flatten.map Prod.fst := by
  induction φ with
  | nil => rfl
  | cons C φ ih =>
      simp only [items, List.flatMap_cons, List.filterMap_append, List.flatten_cons,
        List.map_append] at ih ⊢
      rw [ih]
      simp [List.filterMap_map]

theorem items_filterMap (φ : CNF) :
    (items φ).filterMap (Option.map Prod.fst) = (occs φ).map fun t => t.2.1 := by
  have h : (occs φ).map (fun t => t.2.1) = ((occs φ).map Prod.snd).map Prod.fst := by simp
  rw [h, EmitClique.occs_snd, items_filterMap']

theorem scanV_zero (x : ℕ) : ∀ (ys : List ℕ) (p : ℕ) (fb : Option ℕ),
    scanV x ys 0 p fb = if x ∈ ys then p + ys.idxOf x else fb.getD 0
  | [], p, fb => by simp [scanV]
  | y :: ys, p, fb => by
      by_cases hy : y = x
      · subst hy; simp [scanV]
      · rw [scanV, ite_eq_right hy, scanV_zero x ys (p + 1) fb, List.idxOf_cons_ne _ hy]
        simp only [List.mem_cons, Ne.symm hy, false_or]
        split <;> omega

theorem scanV_count (x : ℕ) : ∀ (r : ℕ) (ys : List ℕ) (p : ℕ) (fb : Option ℕ), r ≤ ys.length →
    scanV x ys r p fb = scanV x (ys.drop r) 0 (p + r)
      (if fb.isSome then fb else if x ∈ ys.take r then some (p + (ys.take r).idxOf x) else none)
  | 0, ys, p, fb, _ => by cases fb <;> simp
  | r + 1, [], p, fb, h => by simp at h
  | r + 1, y :: ys, p, fb, h => by
      rw [scanV, scanV_count x r ys (p + 1) _ (by simp at h; omega)]
      simp only [List.drop_succ_cons, List.take_succ_cons]
      rw [show p + 1 + r = p + (r + 1) by omega]
      congr 1
      by_cases hy : y = x
      · subst hy; cases fb <;> simp
      · cases fb with
        | some q => simp
        | none =>
            simp only [hy, false_and, ite_false, Option.isSome_none, Bool.false_eq_true,
              List.mem_cons, Ne.symm hy, false_or]
            split
            · rw [List.idxOf_cons_ne _ hy]; simp; omega
            · rfl

theorem getElem_ne_of_lt_idxOf : ∀ (l : List ℕ) (x j : ℕ), j < l.idxOf x → (h : j < l.length) →
    l[j] ≠ x
  | [], _, _, _, h => by simp at h
  | y :: l, x, j, hj, h => by
      by_cases hy : y = x
      · subst hy; simp at hj
      · rw [List.idxOf_cons_ne _ hy] at hj
        cases j with
        | zero => simpa using hy
        | succ j => simpa using getElem_ne_of_lt_idxOf l x j (by omega) (by simpa using h)

-- The scan's value. For variables `vs` and a position $o$ in range, the first position after $o$
-- with the variable at $o$, if any, and otherwise the first position with that variable.
def nextScan (vs : List ℕ) (o : ℕ) (x : ℕ) : ℕ :=
  if x ∈ vs.drop (o + 1) then o + 1 + (vs.drop (o + 1)).idxOf x else (vs.take (o + 1)).idxOf x

theorem scanV_next (vs : List ℕ) (o : ℕ) (ho : o < vs.length) :
    scanV vs[o] vs (o + 1) 0 none = nextScan vs o vs[o] := by
  have hmem : vs[o] ∈ vs.take (o + 1) :=
    List.mem_take_iff_getElem.2 ⟨o, by simp; omega, rfl⟩
  rw [scanV_count _ (o + 1) vs 0 none (by omega), scanV_zero]
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false, hmem, ite_true, Option.getD_some,
    nextScan]
  split <;> omega

theorem pairwise_lt_le {l : List ℕ} (hl : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i ≤ j) : l[i] ≤ l[j] := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact (List.pairwise_iff_getElem.1 hl i j hi hj h).le
  · exact le_rfl

theorem pairwise_lt_idx {l : List ℕ} (hl : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l[i] < l[j]) : i < j := by
  by_contra hc
  exact absurd (pairwise_lt_le hl hj hi (by omega)) (by omega)

/-- **The next occurrence is the least later one, or the least one.** For a CNF formula and a
position $o$ below its number of literal occurrences, `nextOcc φ o` is a position of the variable
of $o$; if some position of that variable is greater than $o$, it is the least such position, and
otherwise it is the least position of that variable.

Source: derived here. -/
theorem nextOcc_spec (φ : CNF) {o : ℕ} (ho : o < (occs φ).length) :
    nextOcc φ o ∈ varPositions φ (occVar φ o) ∧
    ((∃ q ∈ varPositions φ (occVar φ o), o < q) →
      o < nextOcc φ o ∧ ∀ q ∈ varPositions φ (occVar φ o), o < q → nextOcc φ o ≤ q) ∧
    ((¬∃ q ∈ varPositions φ (occVar φ o), o < q) →
      ∀ q ∈ varPositions φ (occVar φ o), nextOcc φ o ≤ q) := by
  set l := varPositions φ (occVar φ o) with hl
  have hpw : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmo : o ∈ l := mem_varPositions_self φ ho
  set i := l.idxOf o with hi
  have hil : i < l.length := List.idxOf_lt_length_iff.2 hmo
  have hli : l[i] = o := List.getElem_idxOf hil
  have hpos : 0 < l.length := by omega
  have hnext : nextOcc φ o = l[(i + 1) % l.length]'(Nat.mod_lt _ hpos) := by
    simp only [nextOcc, ← hl, ← hi]
    exact List.getD_eq_getElem _ _ _
  rw [hnext]
  refine ⟨List.getElem_mem _, ?_, ?_⟩
  · rintro ⟨q, hq, hoq⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hij : i < j := pairwise_lt_idx hpw hil hj (by rw [hli]; exact hoq)
    have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    refine ⟨?_, ?_⟩
    · rw [← hli]; exact List.pairwise_iff_getElem.1 hpw i (i + 1) hil (by omega) (by omega)
    · intro q' hq' hoq'
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hq'
      have : i < j' := pairwise_lt_idx hpw hil hj' (by rw [hli]; exact hoq')
      exact pairwise_lt_le hpw _ hj' (by omega)
  · intro hno q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    by_cases hlast : i + 1 < l.length
    · exact absurd ⟨l[i + 1], List.getElem_mem _, by
        rw [← hli]; exact List.pairwise_iff_getElem.1 hpw i (i + 1) hil hlast (by omega)⟩ hno
    · have hmod : (i + 1) % l.length = 0 := by
        rw [show i + 1 = l.length by omega, Nat.mod_self]
      simp only [hmod]
      exact pairwise_lt_le hpw _ hj (Nat.zero_le _)

-- The scan finds the next occurrence. For a CNF formula and a position $o$ below its number of
-- literal occurrences, the scan over its items with countdown $o + 1$, from position $0$ and no
-- fallback, gives `nextOcc φ o`.
theorem scanRes_items (φ : CNF) {o : ℕ} (ho : o < (occs φ).length) :
    scanRes (occVar φ o) (items φ) (o + 1) 0 none = nextOcc φ o := by
  set vs := (occs φ).map fun t => t.2.1 with hvs
  have hlen : vs.length = (occs φ).length := by simp [hvs]
  have hget : ∀ q (hq : q < vs.length), vs[q] = occVar φ q := by
    intro q hq
    simp [hvs, occVar, List.getElem?_eq_getElem (by omega : q < (occs φ).length)]
  have hx : vs[o]'(by omega) = occVar φ o := hget o (by omega)
  rw [scanRes_eq, items_filterMap, ← hvs, ← hx, scanV_next vs o (by omega), hx]
  -- both sides are the least later position of the variable, or the least position
  set x := occVar φ o
  have hmemv : ∀ q, q ∈ varPositions φ x ↔ ∃ hq : q < vs.length, vs[q] = x := by
    intro q
    rw [mem_varPositions]
    constructor
    · rintro ⟨hq, hqx⟩; exact ⟨by omega, by rw [hget]; exact hqx⟩
    · rintro ⟨hq, hqx⟩; exact ⟨by omega, by rw [← hget q hq]; exact hqx⟩
  obtain ⟨hNm, hN1, hN2⟩ := nextOcc_spec φ ho
  have hdrop : x ∈ vs.drop (o + 1) ↔ ∃ q ∈ varPositions φ x, o < q := by
    rw [List.mem_drop_iff_getElem]
    constructor
    · rintro ⟨j, hj, hjx⟩
      exact ⟨o + 1 + j, (hmemv _).2 ⟨by omega, hjx⟩, by omega⟩
    · rintro ⟨q, hq, hoq⟩
      obtain ⟨hql, hqx⟩ := (hmemv q).1 hq
      refine ⟨q - (o + 1), by omega, ?_⟩
      have e : o + 1 + (q - (o + 1)) = q := by omega
      simp only [e]; exact hqx
  apply le_antisymm
  · -- the scan's value is at most nextOcc
    obtain ⟨hNl, hNx⟩ := (hmemv _).1 hNm
    unfold nextScan
    split
    · rename_i hin
      have hd : (vs.drop (o + 1)).idxOf x ≤ nextOcc φ o - (o + 1) := by
        by_contra hc
        have hlt := (hN1 (hdrop.1 hin)).1
        exact getElem_ne_of_lt_idxOf (vs.drop (o + 1)) x (nextOcc φ o - (o + 1)) (by omega)
          (by simp; omega) (by
            have e : o + 1 + (nextOcc φ o - (o + 1)) = nextOcc φ o := by omega
            rw [List.getElem_drop]; simp only [e]; exact hNx)
      have hlt := (hN1 (hdrop.1 hin)).1
      omega
    · rename_i hin
      have hno : ¬∃ q ∈ varPositions φ x, o < q := fun h => hin (hdrop.2 h)
      by_cases hle : nextOcc φ o ≤ o
      · by_contra hc
        exact getElem_ne_of_lt_idxOf (vs.take (o + 1)) x (nextOcc φ o) (by omega)
          (by simp; omega) (by rw [List.getElem_take]; exact hNx)
      · exact absurd ⟨nextOcc φ o, hNm, by omega⟩ hno
  · -- nextOcc is at most the scan's value
    unfold nextScan
    split
    · rename_i hin
      have hd := List.idxOf_lt_length_iff.2 hin
      have hval : vs[o + 1 + (vs.drop (o + 1)).idxOf x]'(by simp at hd; omega) = x := by
        rw [← List.getElem_drop (h := hd)]; exact List.getElem_idxOf hd
      exact (hN1 (hdrop.1 hin)).2 _ ((hmemv _).2 ⟨_, hval⟩) (by omega)
    · rename_i hin
      have hno : ¬∃ q ∈ varPositions φ x, o < q := fun h => hin (hdrop.2 h)
      have hmt : x ∈ vs.take (o + 1) :=
        List.mem_take_iff_getElem.2 ⟨o, by simp; omega, by rw [hget]⟩
      have hd := List.idxOf_lt_length_iff.2 hmt
      have hval : vs[(vs.take (o + 1)).idxOf x]'(by simp at hd; omega) = x := by
        rw [← List.getElem_take (h := hd)]; exact List.getElem_idxOf hd
      exact hN2 hno _ ((hmemv _).2 ⟨_, hval⟩)

/-! ### Occurrences in the walk -/

theorem occs_append (A B : CNF) :
    occs (A ++ B) = occs A ++ (occs B).map fun t => (t.1 + A.length, t.2) := by
  induction A with
  | nil => simp [occs]
  | cons C A ih =>
      rw [List.cons_append, EmitClique.occs_cons, EmitClique.occs_cons, ih]
      simp [Function.comp_def, Nat.add_assoc]

theorem length_occs_eq (φ : CNF) : (occs φ).length = φ.flatten.length := by
  rw [← EmitClique.occs_snd, List.length_map]

-- The occurrence at a position inside a clause. For a formula $A \, C \, B$ with first part $A$, a
-- clause $C$ and a rest $B$, the occurrence at position $|A_{\mathrm{flat}}| + i$, for $i < |C|$,
-- lies in clause $|A|$ and is the literal $C_i$.
theorem occs_getElem_mid (A B : CNF) (C : CNFClause) (i : ℕ) (hi : i < C.length) :
    (occs (A ++ C :: B))[A.flatten.length + i]'(by
      rw [length_occs_eq]; simp; omega) = (A.length, C[i]) := by
  have h : occs (A ++ C :: B) = occs A ++ (occs (C :: B)).map fun t => (t.1 + A.length, t.2) :=
    occs_append A (C :: B)
  have hA : (occs A).length = A.flatten.length := length_occs_eq A
  simp only [h, EmitClique.occs_cons]
  rw [List.getElem_append_right (by omega)]
  simp only [hA, Nat.add_sub_cancel_left, List.map_append, List.map_map]
  rw [List.getElem_append_left (by simpa using hi)]
  simp

theorem occVar_mid (A B : CNF) (C : CNFClause) (i : ℕ) (hi : i < C.length) :
    occVar (A ++ C :: B) (A.flatten.length + i) = C[i].1 ∧
    occPol (A ++ C :: B) (A.flatten.length + i) = C[i].2 ∧
    occClause (A ++ C :: B) (A.flatten.length + i) = A.length := by
  have hlt : A.flatten.length + i < (occs (A ++ C :: B)).length := by
    rw [length_occs_eq]; simp; omega
  have h := occs_getElem_mid A B C i hi
  simp only [occVar, occPol, occClause, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, h, and_self]

-- The blocks of an occurrence. The blocks of the variable triples of $o$ for false and true and of
-- its clause triple.
def occBlk (φ : CNF) (o : ℕ) : List Bool :=
  [varTriple φ o false, varTriple φ o true, clauseTriple φ o].flatMap blk

-- The counter values while the walk handles an occurrence.
def νO (L m W c o nx : ℕ) : Ctr → ℕ
  | .Lc => L | .Mc => m | .Cc => c | .Oc => o | .Nx => nx | .Wc => W | .Ow => L

section WalkSteps

variable (v : Bool) (S : ∀ k, List (Γ k))

theorem wLits_lit (p : Bool) (R : List Sym) (n : ℕ) (h : S .T = .lit p :: R)
    (hO : S .Oc = cnt Sym.cl (n + 1)) :
    Run prog 1 ⟨some (.k .wLits), v, S⟩
      ⟨some (.k (.wName p)), p, update (update S .T R) .Oc (cnt Sym.cl n)⟩ :=
  Run.single (by cases p <;> simp [prog, TM2.stepAux, Emit3.isLit, h, hO])

theorem wLits_end (h : Emit3.isLit (S .T).head? = false) :
    Run prog 1 ⟨some (.k .wLits), v, S⟩ ⟨some (.k .wStart), false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem wStart_nil (h : S .T = []) :
    Run prog 1 ⟨some (.k .wStart), v, S⟩ ⟨some (.q .qA1), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem wStart_cl (R : List Sym) (n : ℕ) (h : S .T = .cl :: R) (hC : S .Cc = cnt Sym.cl (n + 1)) :
    Run prog 1 ⟨some (.k .wStart), v, S⟩
      ⟨some (.k .wLits), false, update (update S .T R) .Cc (cnt Sym.cl n)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h, hC])

end WalkSteps

theorem wClrA_run : ∀ (L : List Sym) (v : Bool) (S : ∀ k, List (Γ k)), S .A = L →
    ∃ v' S', Run prog (L.length + 1) ⟨some (.k .wClrA), v, S⟩ ⟨some (.k .wClrN), v', S'⟩ ∧
      S' .A = [] ∧ ∀ k, k ≠ .A → S' k = S k
  | [], v, S, h => ⟨false, S, Run.single (by simp [prog, TM2.stepAux, h]), h, fun _ _ => rfl⟩
  | y :: L, v, S, h => by
      have r₁ : Run prog 1 ⟨some (.k .wClrA), v, S⟩ ⟨some (.k .wClrA), true, update S .A L⟩ :=
        Run.single (by simp [prog, TM2.stepAux, h])
      obtain ⟨v₂, S₂, r₂, hA₂, f₂⟩ := wClrA_run L true (update S .A L) (by simp)
      exact ⟨v₂, S₂, (r₁.trans r₂).of_eq (by simp; omega), hA₂,
        fun k hk => by rw [f₂ k hk, update_of_ne hk]⟩

theorem val_cl (L m W c o nx : ℕ) (p : Bool) :
    [val (νO L m W c o nx) (.cl p) 0, val (νO L m W c o nx) (.cl p) 1,
      val (νO L m W c o nx) (.cl p) 2] = [L + c, 3 * L + c, 4 * L + 2 * o + p.toNat] := by
  simp [val, rcp, rcc, νO]; omega

theorem val_vt (L m W c o nx : ℕ) :
    [val (νO L m W c o nx) .vt 0, val (νO L m W c o nx) .vt 1, val (νO L m W c o nx) .vt 2] =
      [nx, 2 * L + o, 4 * L + 2 * o] := by
  simp [val, rcp, rcc, νO]; omega

theorem val_vf (L m W c o nx : ℕ) :
    [val (νO L m W c o nx) .vf 0, val (νO L m W c o nx) .vf 1, val (νO L m W c o nx) .vf 2] =
      [o, 2 * L + o, 4 * L + 2 * o + 1] := by
  simp [val, rcp, rcc, νO]; omega

-- One occurrence of the walk. From the walk's literal label with the tokens of a literal $l$ (as
-- they lie on the token stack) on top of `T`, where $l$ is occurrence $o$ of the formula, in clause
-- $c$, the counter `Oc` holding $o + 1$ and the other stacks in their walk state, the machine
-- returns to the literal label within the step bound of the statement, with the literal's tokens
-- popped, `Oc` holding $o$, the blocks of occurrence $o$ pushed onto the output and every other
-- stack unchanged.
theorem occ_run (φ : CNF) (W N : ℕ) (l : ℕ × Bool) (o c : ℕ) (R : List Sym)
    (hR : R.head?.bind Sym.bit? = none) (ho : o < (occs φ).length) (hx : occVar φ o = l.1)
    (hp : occPol φ o = l.2) (hc : occClause φ o = c)
    (hN1 : ((items φ).flatMap fTok).length ≤ N) (hN2 : (occs φ).length ≤ N) (hN5 : c ≤ N)
    (v : Bool) (S : ∀ k, List (Γ k))
    (hT : S .T = Check.litRev l ++ R) (hOc : S .Oc = cnt Sym.cl (o + 1))
    (hCc : S .Cc = cnt Sym.cl c) (hLc : S .Lc = cnt Sym.cl (occs φ).length)
    (hMc : S .Mc = cnt Sym.cl φ.length) (hWc : S .Wc = cnt Sym.cl W)
    (hOw : S .Ow = cnt Sym.cl (occs φ).length) (hNx : S .Nx = []) (hA : S .A = [])
    (hF : S .F = (items φ).flatMap fTok) (hE : S .E = []) (hX : S .X = []) (hY : S .Y = [])
    (hP : S .P = []) (hRR : S .R = []) (hFb : S .Fb = []) (hV : S .V = []) (hH : S .H = [])
    (hB : S .Bt = []) (hTmp : S .Tmp = []) :
    ∃ v' S', RunLe prog (N * (2 * N + 400) + 300) ⟨some (.k .wLits), v, S⟩
      ⟨some (.k .wLits), v', S'⟩ ∧ S' .T = R ∧ S' .Oc = cnt Sym.cl o ∧
      S' .O = occBlk φ o ++ S .O ∧ ∀ k, k ≠ .T → k ≠ .O → k ≠ .Oc → S' k = S k := by
  set L := (occs φ).length with hL
  have hT' : S .T = .lit l.2 :: ((name l.1).reverse ++ R) := by rw [hT]; simp [Check.litRev]
  have r₁ := wLits_lit v S l.2 _ o hT' hOc
  set S₁ := update (update S .T ((name l.1).reverse ++ R)) .Oc (cnt Sym.cl o) with hS₁
  have g₁ : ∀ k, k ≠ .T → k ≠ .Oc → S₁ k = S k := fun k h1 h2 => by
    rw [hS₁, update_of_ne h2, update_of_ne h1]
  obtain ⟨v₂, S₂, r₂, h2T, h2A, g₂⟩ := moveB_run (M := prog) (self := .k (.wName l.2))
    (next := .s l.2 .sIA) (a := .T) (b := .A) (d := Sym.bit?) (g := Sym.bit) rfl (by decide)
    (encodeNat l.1).reverse (name l.1).reverse R l.2 S₁ (by rw [hS₁, update_of_ne (by decide),
      update_self]) (Lookup.isBitBlock_rev _) hR
  have hA₂ : S₂ .A = name l.1 := by
    rw [h2A, g₁ _ (by decide) (by decide), hA, List.append_nil, List.map_reverse,
      List.reverse_reverse]
  have f₂ : ∀ k, k ≠ .T → k ≠ .A → k ≠ .Oc → S₂ k = S k := fun k h1 h2 h3 => by
    rw [g₂ k h1 h2, g₁ k h1 h3]
  have hOc₂ : S₂ .Oc = cnt Sym.cl o := by
    rw [g₂ _ (by decide) (by decide), hS₁, update_self]
  obtain ⟨v₃, S₃, r₃, hNx₃, f₃⟩ := fullScan_run l.2 l.1 o N (items φ) v₂ S₂
    (by rw [f₂ _ (by decide) (by decide) (by decide), hF]) hA₂
    (by rw [f₂ _ (by decide) (by decide) (by decide), hE])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hX])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hY])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hP])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hRR])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hFb])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hNx])
    (by rw [f₂ _ (by decide) (by decide) (by decide), hTmp]) hOc₂ hN1 (by omega)
  have hnx : scanRes l.1 (items φ) (o + 1) 0 none = nextOcc φ o := by
    rw [← hx]; exact scanRes_items φ ho
  rw [hnx] at hNx₃
  set ν := νO L φ.length W c o (nextOcc φ o) with hν
  have hc₃ : ∀ k, k ≠ .Nx → k ≠ .T → k ≠ .A → k ≠ .Oc → S₃ k = S k := fun k h0 h1 h2 h3 => by
    rw [f₃ k h0, f₂ k h1 h2 h3]
  have hcs : ∀ cc : Ctr, S₃ cc.k = cnt cc.u (ν cc) := by
    intro cc
    cases cc
    · change S₃ .Lc = cnt Sym.cl L
      rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hLc]
    · change S₃ .Mc = cnt Sym.cl φ.length
      rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hMc]
    · change S₃ .Cc = cnt Sym.cl c
      rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hCc]
    · change S₃ .Oc = cnt Sym.cl o
      rw [f₃ _ (by decide), hOc₂]
    · change S₃ .Nx = cnt Sym.cl (nextOcc φ o)
      exact hNx₃
    · change S₃ .Wc = cnt Sym.cl W
      rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hWc]
    · change S₃ .Ow = cnt Sym.cl L
      rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hOw]
  have e3 : ∀ k, k = .V ∨ k = .H ∨ k = .Bt ∨ k = .Tmp → S₃ k = [] := by
    rintro k (rfl | rfl | rfl | rfl)
    · rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hV]
    · rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hH]
    · rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hB]
    · rw [hc₃ _ (by decide) (by decide) (by decide) (by decide), hTmp]
  obtain ⟨v₄, S₄, r₄, hO₄, f₄⟩ := tri_run ν (.cl l.2) v₃ S₃ hcs (e3 _ (by simp))
    (e3 _ (by simp)) (e3 _ (by simp)) (e3 _ (by simp))
  have hcs₄ : ∀ cc : Ctr, S₄ cc.k = cnt cc.u (ν cc) := fun cc => by
    rw [f₄ _ (Ctr.k_ne_O cc)]; exact hcs cc
  obtain ⟨v₅, S₅, r₅, hO₅, f₅⟩ := tri_run ν .vt v₄ S₄ hcs₄
    (by rw [f₄ _ (by decide), e3 _ (by simp)]) (by rw [f₄ _ (by decide), e3 _ (by simp)])
    (by rw [f₄ _ (by decide), e3 _ (by simp)]) (by rw [f₄ _ (by decide), e3 _ (by simp)])
  have hcs₅ : ∀ cc : Ctr, S₅ cc.k = cnt cc.u (ν cc) := fun cc => by
    rw [f₅ _ (Ctr.k_ne_O cc)]; exact hcs₄ cc
  obtain ⟨v₆, S₆, r₆, hO₆, f₆⟩ := tri_run ν .vf v₅ S₅ hcs₅
    (by rw [f₅ _ (by decide), f₄ _ (by decide), e3 _ (by simp)])
    (by rw [f₅ _ (by decide), f₄ _ (by decide), e3 _ (by simp)])
    (by rw [f₅ _ (by decide), f₄ _ (by decide), e3 _ (by simp)])
    (by rw [f₅ _ (by decide), f₄ _ (by decide), e3 _ (by simp)])
  have ea : afterTri (.cl l.2) = .e (.tri .vt) := rfl
  have eb : afterTri .vt = .e (.tri .vf) := rfl
  have ec : afterTri .vf = .k .wClrA := rfl
  rw [ea] at r₄; rw [eb] at r₅; rw [ec] at r₆
  have f₆' : ∀ k, k ≠ .O → S₆ k = S₃ k := fun k hk => by rw [f₆ k hk, f₅ k hk, f₄ k hk]
  obtain ⟨v₇, S₇, r₇, hA₇, f₇⟩ := wClrA_run (name l.1) v₆ S₆
    (by rw [f₆' _ (by decide), f₃ _ (by decide), hA₂])
  have r₈ := xfer_run (M := prog) (self := .k .wClrN) (next := .k .wLits) (k := .Nx) (ps := [])
    rfl (by simp) (by simp) Sym.cl (nextOcc φ o) v₇ S₇
    (by rw [f₇ _ (by decide), f₆' _ (by decide), hNx₃])
  have hnl : nextOcc φ o < L := nextOcc_lt φ ho
  have henc : (encodeNat l.1).length ≤ N := by
    have h1 : (Check.litRev l).length ≤ (S .T).length := by rw [hT]; simp
    have h2 : (encodeNat l.1).length ≤ ((items φ).flatMap fTok).length := by
      have hmem : (occVar φ o, occPol φ o) ∈ φ[occClause φ o]'(occClause_lt φ ho) :=
        mem_getElem_occClause φ ho
      rw [hx, hp] at hmem
      have hl : l ∈ φ.flatten := by
        rw [List.mem_flatten]; exact ⟨_, List.getElem_mem _, by simpa using hmem⟩
      have hsome : some l ∈ items φ := by
        simp only [items, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton]
        obtain ⟨C, hC, hlC⟩ := List.mem_flatten.1 hl
        exact ⟨C, hC, Or.inl ⟨l, hlC, rfl⟩⟩
      have hsub : List.Sublist (fTok (some l)) ((items φ).flatMap fTok) := by
        obtain ⟨as, bs, hab⟩ := List.append_of_mem hsome
        rw [hab, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      have := hsub.length_le
      rw [show (fTok (some l)).length = (encodeNat l.1).length + 1 by
        simp only [fTok, List.length_append, List.length_map, List.length_singleton]] at this
      omega
    omega
  have hvals_cl := val_cl L φ.length W c o (nextOcc φ o) l.2
  have hvals_vt := val_vt L φ.length W c o (nextOcc φ o)
  have hvals_vf := val_vf L φ.length W c o (nextOcc φ o)
  simp only [List.cons.injEq, and_true] at hvals_cl hvals_vt hvals_vf
  have hcost : 10 * (val ν (.cl l.2) 0 + val ν (.cl l.2) 1 + val ν (.cl l.2) 2) + 70 +
      (10 * (val ν .vt 0 + val ν .vt 1 + val ν .vt 2) + 70) +
      (10 * (val ν .vf 0 + val ν .vf 1 + val ν .vf 2) + 70) ≤ 320 * N + 230 := by
    rw [hvals_cl.1, hvals_cl.2.1, hvals_cl.2.2, hvals_vt.1, hvals_vt.2.1, hvals_vt.2.2,
      hvals_vf.1, hvals_vf.2.1, hvals_vf.2.2]
    have := Bool.toNat_le l.2
    omega
  refine ⟨Flag.tag false, _, (((((r₁.trans r₂).le le_rfl).trans r₃).trans
    ((r₄.trans r₅).trans r₆)).trans ((r₇.trans r₈).le le_rfl)).mono ?_, ?_, ?_, ?_,
    fun k h1 h2 h3 => ?_⟩
  · simp only [List.length_reverse, List.length_map, name]
    nlinarith
  · simp [addU_nil', f₇ .T (by decide), f₆' .T (by decide), f₃ .T (by decide), h2T]
  · simp [addU_nil', f₇ .Oc (by decide), f₆' .Oc (by decide), f₃ .Oc (by decide), hOc₂]
  · simp only [addU_nil', update_of_ne (show K.O ≠ K.Nx by decide), f₇ .O (by decide)]
    rw [hO₆, hO₅, hO₄, f₃ .O (by decide), f₂ .O (by decide) (by decide) (by decide)]
    rw [hvals_cl.1, hvals_cl.2.1, hvals_cl.2.2, hvals_vt.1, hvals_vt.2.1, hvals_vt.2.2,
      hvals_vf.1, hvals_vf.2.1, hvals_vf.2.2]
    simp only [occBlk, varTriple, clauseTriple, ← hL, hc, hp, ite_true, ite_false,
      Bool.not_true, Bool.not_false, Bool.toNat_false, Bool.toNat_true, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, Bool.false_eq_true, Nat.add_zero]
  · simp only [addU_nil']
    by_cases e1 : k = .Nx
    · subst e1; simp [hNx]
    rw [update_of_ne e1]
    by_cases e2 : k = .A
    · subst e2; rw [hA₇, hA]
    rw [f₇ k e2, f₆' k h2, f₃ k e1, f₂ k h1 e2 h3]

-- The walk state. The stacks other than `T`, `O`, `Oc`, `Cc` (and the unused `G`, `Wd`, `Od`) as
-- the walk keeps them: the counters `Lc`, `Mc`, `Wc`, `Ow` hold $L$, $m$, $W$, $L$, `F` holds the
-- items' tokens in reading order, and the other work stacks are empty.
def WS (φ : CNF) (W : ℕ) (S : ∀ k, List (Γ k)) : Prop :=
  S .Lc = cnt Sym.cl (occs φ).length ∧ S .Mc = cnt Sym.cl φ.length ∧ S .Wc = cnt Sym.cl W ∧
    S .Ow = cnt Sym.cl (occs φ).length ∧ S .Nx = [] ∧ S .A = [] ∧
    S .F = (items φ).flatMap fTok ∧ S .E = [] ∧ S .X = [] ∧ S .Y = [] ∧ S .P = [] ∧ S .R = [] ∧
    S .Fb = [] ∧ S .V = [] ∧ S .H = [] ∧ S .Bt = [] ∧ S .Tmp = []

theorem WS.congr {φ : CNF} {W : ℕ} {S S' : ∀ k, List (Γ k)} (h : WS φ W S)
    (h' : ∀ k, k ≠ .T → k ≠ .O → k ≠ .Oc → k ≠ .Cc → S' k = S k) : WS φ W S' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h' _ (by decide) (by decide) (by decide) (by decide)]; assumption)

-- The literals of one clause. From the walk's literal label with the literals of the first $k$
-- literals of clause $C$ (as they lie on the token stack, last first) on top of `T`, above a list
-- that is empty or starts with a clause marker, where $\varphi = A \, C \, B$, the counter `Oc`
-- holding $|A_{\mathrm{flat}}| + k$, `Cc` holding $|A|$ and the walk state, the machine reaches the
-- walk's clause label within the step bound of the statement, with those tokens popped, `Oc`
-- holding $|A_{\mathrm{flat}}|$, the blocks of the occurrences $|A_{\mathrm{flat}}|, \dots,
-- |A_{\mathrm{flat}}| + k - 1$ pushed onto the output and every other stack unchanged.
theorem lits_run (A B : CNF) (C : CNFClause) (W N : ℕ) (R : List Sym)
    (hR : R = [] ∨ R.head? = some .cl)
    (hN1 : ((items (A ++ C :: B)).flatMap fTok).length ≤ N) (hN2 : (occs (A ++ C :: B)).length ≤ N)
    (hN3 : (A ++ C :: B).length ≤ N) :
    ∀ k ≤ C.length, ∀ (v : Bool) (S : ∀ k, List (Γ k)),
    S .T = (C.take k).reverse.flatMap Check.litRev ++ R →
    S .Oc = cnt Sym.cl (A.flatten.length + k) → S .Cc = cnt Sym.cl A.length →
    WS (A ++ C :: B) W S →
    ∃ v' S', RunLe prog (k * (N * (2 * N + 400) + 300) + 1) ⟨some (.k .wLits), v, S⟩
      ⟨some (.k .wStart), v', S'⟩ ∧ S' .T = R ∧ S' .Oc = cnt Sym.cl A.flatten.length ∧
      S' .O = (List.range' A.flatten.length k).flatMap (occBlk (A ++ C :: B)) ++ S .O ∧
      ∀ k, k ≠ .T → k ≠ .O → k ≠ .Oc → S' k = S k := by
  set φ := A ++ C :: B with hφ
  have hRl : Emit3.isLit R.head? = false := by rcases hR with rfl | h <;> simp [Emit3.isLit, *]
  have hRb : R.head?.bind Sym.bit? = none := by rcases hR with rfl | h <;> simp [Sym.bit?, *]
  intro k
  induction k with
  | zero =>
      intro _ v S hT hOc hCc hws
      have r := wLits_end v S (by rw [hT]; simpa using hRl)
      exact ⟨false, S, r.le (by omega), by simpa using hT, by simpa using hOc, by simp,
        fun _ _ _ _ => rfl⟩
  | succ k ih =>
      intro hk v S hT hOc hCc hws
      have hkC : k < C.length := by omega
      obtain ⟨hvar, hpol, hcl⟩ := occVar_mid A B C k hkC
      have ho : A.flatten.length + k < (occs φ).length := by
        rw [length_occs_eq]; simp [hφ]; omega
      have hT' : S .T = Check.litRev C[k] ++ ((C.take k).reverse.flatMap Check.litRev ++ R) := by
        rw [hT, List.take_succ_eq_append_getElem hkC]
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, List.append_assoc]
      have hR' : ((C.take k).reverse.flatMap Check.litRev ++ R).head?.bind Sym.bit? = none := by
        cases h : (C.take k).reverse with
        | nil => simpa using hRb
        | cons l ls => simp [Check.litRev, Sym.bit?]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hws
      obtain ⟨v₁, S₁, r₁, hT₁, hOc₁, hO₁, f₁⟩ := occ_run φ W N C[k] (A.flatten.length + k)
        A.length _ hR' ho hvar hpol hcl hN1 hN2 (by simp [hφ] at hN3; omega) v S hT'
        (by rw [hOc, Nat.add_assoc]) hCc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      obtain ⟨v₂, S₂, r₂, hT₂, hOc₂, hO₂, f₂⟩ := ih (by omega) v₁ S₁ hT₁ hOc₁
        (by rw [f₁ _ (by decide) (by decide) (by decide), hCc])
        (WS.congr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
          fun k a b c _ => f₁ k a b c)
      refine ⟨v₂, S₂, (r₁.trans r₂).mono (by rw [Nat.add_mul, one_mul]; omega), hT₂, hOc₂, ?_,
        fun j a b c => by rw [f₂ j a b c, f₁ j a b c]⟩
      rw [hO₂, hO₁, List.range'_concat, List.flatMap_append, List.append_assoc]
      simp

-- The walk. From the walk's clause label with the tokens of the first $j$ clauses of $\varphi$ (as
-- they lie on the token stack, last clause first) on `T`, the counter `Oc` holding the number of
-- their literals, `Cc` holding $j$ and the walk state, the machine reaches the universe label
-- within the step bound of the statement, with `T` empty and the blocks of the occurrences of those
-- clauses pushed onto the output.
theorem walk_run (φ : CNF) (W N : ℕ) (hN1 : ((items φ).flatMap fTok).length ≤ N)
    (hN2 : (occs φ).length ≤ N) (hN3 : φ.length ≤ N) :
    ∀ j ≤ φ.length, ∀ (v : Bool) (S : ∀ k, List (Γ k)),
    S .T = (φ.take j).reverse.flatMap Check.clRev →
    S .Oc = cnt Sym.cl (φ.take j).flatten.length → S .Cc = cnt Sym.cl j → WS φ W S →
    ∃ v' S', RunLe prog ((φ.take j).flatten.length * (N * (2 * N + 400) + 300) + 3 * j + 1)
      ⟨some (.k .wStart), v, S⟩ ⟨some (.q .qA1), v', S'⟩ ∧
      S' .O = (List.range (φ.take j).flatten.length).flatMap (occBlk φ) ++ S .O ∧
      ∀ k, k ≠ .T → k ≠ .O → k ≠ .Oc → k ≠ .Cc → S' k = S k := by
  intro j
  induction j with
  | zero =>
      intro _ v S hT hOc hCc hws
      exact ⟨true, S, (wStart_nil v S (by simpa using hT)).le (by omega), by simp,
        fun _ _ _ _ _ => rfl⟩
  | succ j ih =>
      intro hj v S hT hOc hCc hws
      have hjl : j < φ.length := by omega
      set A := φ.take j with hA
      set C := φ[j] with hC
      set B := φ.drop (j + 1) with hB
      have hφ : φ = A ++ C :: B := by
        rw [hA, hC, hB, List.getElem_cons_drop hjl]; exact (List.take_append_drop j φ).symm
      have htake : φ.take (j + 1) = A ++ [C] := List.take_succ_eq_append_getElem hjl
      have hT' : S .T = .cl :: ((C.reverse.flatMap Check.litRev) ++
          A.reverse.flatMap Check.clRev) := by
        rw [hT, htake]; simp [Check.clRev]
      have r₁ := wStart_cl v S _ j hT' hCc
      set S₁ := update (update S .T ((C.reverse.flatMap Check.litRev) ++
        A.reverse.flatMap Check.clRev)) .Cc (cnt Sym.cl j) with hS₁
      have g₁ : ∀ k, k ≠ .T → k ≠ .Cc → S₁ k = S k := fun k a b => by
        rw [hS₁, update_of_ne b, update_of_ne a]
      have hR : A.reverse.flatMap Check.clRev = [] ∨
          (A.reverse.flatMap Check.clRev).head? = some .cl := by
        cases h : A.reverse with
        | nil => left; rfl
        | cons C' Cs => right; simp [Check.clRev]
      have hAl : A.length = j := by rw [hA, List.length_take]; omega
      rw [hφ] at hN1 hN2 hN3 hws
      obtain ⟨v₂, S₂, r₂, hT₂, hOc₂, hO₂, f₂⟩ := lits_run A B C W N _ hR hN1 hN2 hN3
        C.length le_rfl false S₁ (by rw [hS₁, update_of_ne (by decide), update_self,
          List.take_length])
        (by rw [g₁ _ (by decide) (by decide), hOc, htake]; simp)
        (by rw [hS₁, update_self, hAl])
        (WS.congr hws fun k a b c d => g₁ k a d)
      rw [← hφ] at hO₂ hN1 hN2 hN3
      obtain ⟨v₃, S₃, r₃, hO₃, f₃⟩ := ih (by omega) v₂ S₂ hT₂ hOc₂
        (by rw [f₂ _ (by decide) (by decide) (by decide), hS₁, update_self])
        (WS.congr (by rw [← hφ] at hws; exact hws) fun k a b c d => by
          rw [f₂ k a b c, g₁ k a d])
      have hlen : (φ.take (j + 1)).flatten.length = A.flatten.length + C.length := by
        rw [htake]; simp
      have hCN : C.length * (N * (2 * N + 400) + 300) + A.flatten.length *
          (N * (2 * N + 400) + 300) = (φ.take (j + 1)).flatten.length *
          (N * (2 * N + 400) + 300) := by rw [hlen]; ring
      refine ⟨v₃, S₃, ((r₁.le le_rfl).trans (r₂.trans r₃)).mono (by nlinarith), ?_,
        fun k a b c d => by rw [f₃ k a b c d, f₂ k a b c, g₁ k a d]⟩
      rw [hO₃, hO₂, g₁ _ (by decide) (by decide), hlen, ← List.append_assoc,
        ← List.flatMap_append, List.range_add, List.range'_eq_map_range]

/-! ### Validation -/

section ValSteps

variable (v : Bool) (S : ∀ k, List (Γ k))

theorem start_nil (h : S .T = []) :
    Run prog 1 ⟨some (.v .start), v, S⟩ ⟨some (.v .yes), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem start_cl (R : List Sym) (h : S .T = .cl :: R) :
    Run prog 1 ⟨some (.v .start), v, S⟩ ⟨some (.v (.vlits 0)), false,
      update (update (update (update S .T R) .F (.cl :: S .F)) .G (.cl :: S .G)) .Mc
        (.cl :: S .Mc)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem vlits_nil (k : Fin 4) (h : S .T = []) :
    Run prog 1 ⟨some (.v (.vlits k)), v, S⟩
      ⟨some (if k = 0 then .v .bad else .v .mvG), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem vlits_cl0 (R : List Sym) (h : S .T = .cl :: R) :
    Run prog 1 ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

theorem vlits_cl (k : Fin 4) (hk : k ≠ 0) (R : List Sym) (h : S .T = .cl :: R) :
    Run prog 1 ⟨some (.v (.vlits k)), v, S⟩ ⟨some (.v (.vlits 0)), true,
      update (update (update (update S .T R) .F (.cl :: S .F)) .G (.cl :: S .G)) .Mc
        (.cl :: S .Mc)⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h, hk])

theorem vlits_lit3 (p : Bool) (R : List Sym) (h : S .T = .lit p :: R) :
    Run prog 1 ⟨some (.v (.vlits 3)), v, S⟩ ⟨some (.v .bad), true, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h, Emit3.isLit])

theorem vlits_lit (k : Fin 4) (hk : k.val < 3) (p : Bool) (R : List Sym) (h : S .T = .lit p :: R) :
    Run prog 1 ⟨some (.v (.vlits k)), v, S⟩ ⟨some (.v (.vname (k + 1))), p,
      update (update (update (update (update S .T R) .F (.lit p :: S .F)) .G (.lit p :: S .G))
        .Lc (.cl :: S .Lc)) .Wc (if k = 0 then S .Wc else .cl :: S .Wc)⟩ := by
  have hk3 : k ≠ 3 := fun h => by rw [h] at hk; simp at hk
  by_cases hk0 : k = 0
  · subst hk0
    cases p <;> exact Run.single (by simp [prog, TM2.stepAux, h, Emit3.isLit])
  · cases p <;> exact Run.single (by simp [prog, TM2.stepAux, h, Emit3.isLit, hk0, hk3])

theorem vname_bit (k : Fin 4) (b : Bool) (R : List Sym) (h : S .T = .bit b :: R) :
    Run prog 1 ⟨some (.v (.vname k)), v, S⟩ ⟨some (.v (.vname k)), b,
      update (update (update S .T R) .F (.bit b :: S .F)) .G (.bit b :: S .G)⟩ :=
  Run.single (by cases b <;> simp [prog, TM2.stepAux, h, isBitO, Sym.bit?])

theorem vname_end (k : Fin 4) (h : isBitO (S .T).head? = false) :
    Run prog 1 ⟨some (.v (.vname k)), v, S⟩ ⟨some (.v (.vlits k)), false, S⟩ :=
  Run.single (by simp [prog, TM2.stepAux, h])

end ValSteps

theorem vname_run (k : Fin 4) : ∀ (bs : List Bool) (R : List Sym), isBitO R.head? = false →
    ∀ (v : Bool) (S : ∀ k, List (Γ k)), S .T = bs.map Sym.bit ++ R →
    ∃ v' S', Run prog (bs.length + 1) ⟨some (.v (.vname k)), v, S⟩ ⟨some (.v (.vlits k)), v', S'⟩ ∧
      S' .T = R ∧ S' .F = (bs.map Sym.bit).reverse ++ S .F ∧
      S' .G = (bs.map Sym.bit).reverse ++ S .G ∧ ∀ j, j ≠ .T → j ≠ .F → j ≠ .G → S' j = S j
  | [], R, hR, v, S, hT => ⟨false, S, vname_end v S k (by simpa [hT] using hR), by simpa using hT,
      by simp, by simp, fun _ _ _ _ => rfl⟩
  | b :: bs, R, hR, v, S, hT => by
      have r₁ := vname_bit v S k b (bs.map Sym.bit ++ R) (by simpa using hT)
      obtain ⟨v₂, S₂, r₂, hT₂, hF₂, hG₂, f₂⟩ := vname_run k bs R hR b
        (update (update (update S .T (bs.map Sym.bit ++ R)) .F (.bit b :: S .F)) .G
          (.bit b :: S .G)) (by simp)
      refine ⟨v₂, S₂, (r₁.trans r₂).of_eq (by simp; omega), hT₂, by simp [hF₂], by simp [hG₂],
        fun j h1 h2 h3 => by rw [f₂ j h1 h2 h3]; simp [h1, h2, h3]⟩

-- Whether a clause has between one and three literals.
def goodC (C : CNFClause) : Bool := !C.isEmpty && decide (C.length ≤ 3)

theorem goodC_iff (C : CNFClause) : goodC C = true ↔ 0 < C.length ∧ C.length ≤ 3 := by
  cases C with
  | nil => simp [goodC]
  | cons l C => simp [goodC]

theorem litRev_eq (l : ℕ × Bool) :
    Check.litRev l = .lit l.2 :: ((encodeNat l.1).reverse.map Sym.bit) := by
  simp [Check.litRev, List.map_reverse]

theorem isBitO_head_litRev (Ls : List (ℕ × Bool)) (R : List Sym)
    (hR : R = [] ∨ R.head? = some .cl) : isBitO (Ls.flatMap Check.litRev ++ R).head? = false := by
  cases Ls with
  | nil => rcases hR with rfl | h <;> simp [isBitO, Sym.bit?, *]
  | cons l Ls => simp [Check.litRev, isBitO, Sym.bit?]

-- Validating the literals of a clause. From the validation label after $i \le 3$ literals of the
-- current clause, with literals `Ls` (as they lie on the token stack) on top of `T` above a list
-- that is empty or starts with a clause marker, the counters `Lc` and `Wc` holding $l_0 + i$ and
-- $w_0 + (i - 1)$: if $i + |Ls| \le 3$, the machine reaches the validation label after $i + |Ls|$
-- literals with those tokens moved onto `F` and `G` (reversed) and the counters advanced; otherwise
-- it reaches the bad label.
theorem vlits_run (R : List Sym) (hR : R = [] ∨ R.head? = some .cl) :
    ∀ (Ls : List (ℕ × Bool)) (i : ℕ) (hi : i ≤ 3) (l₀ w₀ : ℕ) (v : Bool) (S : ∀ k, List (Γ k)),
    S .T = Ls.flatMap Check.litRev ++ R → S .Lc = cnt Sym.cl (l₀ + i) →
    S .Wc = cnt Sym.cl (w₀ + (i - 1)) →
    (∀ h : i + Ls.length ≤ 3, ∃ v' S', RunLe prog (2 * (Ls.flatMap Check.litRev).length + 1)
        ⟨some (.v (.vlits ⟨i, by omega⟩)), v, S⟩
        ⟨some (.v (.vlits ⟨i + Ls.length, by omega⟩)), v', S'⟩ ∧
        S' .T = R ∧ S' .F = (Ls.flatMap Check.litRev).reverse ++ S .F ∧
        S' .G = (Ls.flatMap Check.litRev).reverse ++ S .G ∧
        S' .Lc = cnt Sym.cl (l₀ + i + Ls.length) ∧ S' .Wc = cnt Sym.cl (w₀ + (i + Ls.length - 1)) ∧
        ∀ k, k ≠ .T → k ≠ .F → k ≠ .G → k ≠ .Lc → k ≠ .Wc → S' k = S k) ∧
    (3 < i + Ls.length → ∃ v' S', RunLe prog (2 * (Ls.flatMap Check.litRev).length + 1)
        ⟨some (.v (.vlits ⟨i, by omega⟩)), v, S⟩ ⟨some (.v .bad), v', S'⟩ ∧ S' .O = S .O) := by
  intro Ls
  induction Ls with
  | nil =>
      intro i hi l₀ w₀ v S hT hL hW
      refine ⟨fun _ => ⟨v, S, ?_, by simpa using hT, by simp, by simp, by simpa using hL,
        by simpa using hW, fun _ _ _ _ _ _ => rfl⟩, fun h => absurd h (by simp; omega)⟩
      exact RunLe.refl _ _
  | cons l Ls ih =>
      intro i hi l₀ w₀ v S hT hL hW
      have hT' : S .T = .lit l.2 :: ((encodeNat l.1).reverse.map Sym.bit ++
          (Ls.flatMap Check.litRev ++ R)) := by rw [hT, List.flatMap_cons, litRev_eq]; simp
      have hlen : ((l :: Ls).flatMap Check.litRev).length =
          (encodeNat l.1).length + 1 + (Ls.flatMap Check.litRev).length := by
        rw [List.flatMap_cons, List.length_append, Check.litRev_length]
      by_cases hi3 : i = 3
      · subst hi3
        refine ⟨fun h => absurd h (by simp), fun _ => ⟨true, S, (vlits_lit3 v S l.2 _ hT').le ?_,
          rfl⟩⟩
        rw [hlen]; omega
      · have hlt : i < 3 := by omega
        have r₁ := vlits_lit v S ⟨i, by omega⟩ (by simpa using hlt) l.2 _ hT'
        have hfin : (⟨i, by omega⟩ : Fin 4) + 1 = ⟨i + 1, by omega⟩ := by
          ext; rw [Fin.val_add]; simp only [Fin.val_one]; omega
        rw [hfin] at r₁
        set S₁ := update (update (update (update (update S .T ((encodeNat l.1).reverse.map Sym.bit
          ++ (Ls.flatMap Check.litRev ++ R))) .F (.lit l.2 :: S .F)) .G (.lit l.2 :: S .G))
            .Lc (.cl :: S .Lc)) .Wc (if (⟨i, by omega⟩ : Fin 4) = 0 then S .Wc else .cl :: S .Wc)
          with hS₁
        obtain ⟨v₂, S₂, r₂, hT₂, hF₂, hG₂, f₂⟩ := vname_run ⟨i + 1, by omega⟩
          (encodeNat l.1).reverse (Ls.flatMap Check.litRev ++ R) (isBitO_head_litRev Ls R hR) l.2
          S₁ (by simp [hS₁])
        have hW₂ : S₂ .Wc = cnt Sym.cl (w₀ + (i + 1 - 1)) := by
          rw [f₂ _ (by decide) (by decide) (by decide), hS₁, update_self]
          by_cases h0 : i = 0
          · subst h0; simp [hW]
          · have : (⟨i, by omega⟩ : Fin 4) ≠ 0 := by
              intro h; exact h0 (by simpa using congrArg Fin.val h)
            rw [ite_eq_right this, hW]
            simp only [cnt, ← List.replicate_succ]
            congr 1; omega
        have hL₂ : S₂ .Lc = cnt Sym.cl (l₀ + (i + 1)) := by
          rw [f₂ _ (by decide) (by decide) (by decide), hS₁, update_of_ne (by decide), update_self,
            hL]
          simp only [cnt, ← List.replicate_succ, Nat.add_assoc]
        obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega) l₀ w₀ v₂ S₂ hT₂ hL₂ hW₂
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨v₃, S₃, r₃, hT₃, hF₃, hG₃, hL₃, hW₃, f₃⟩ := ih1 (by simp at h; omega)
          have e : (⟨i + 1 + Ls.length, by simp at h; omega⟩ : Fin 4) =
              ⟨i + (l :: Ls).length, by omega⟩ := by ext; simp; omega
          rw [e] at r₃
          have rr := ((r₁.trans r₂).le le_rfl).trans r₃
          refine ⟨v₃, S₃, rr.mono ?_, hT₃, ?_, ?_, ?_, ?_, fun k a b c d e' => ?_⟩
          · rw [hlen]; simp only [List.length_reverse]; omega
          · rw [hF₃, hF₂, hS₁]
            simp [List.flatMap_cons, litRev_eq, List.map_reverse]
          · rw [hG₃, hG₂, hS₁]
            simp [List.flatMap_cons, litRev_eq, List.map_reverse]
          · rw [hL₃]; congr 1; simp only [List.length_cons]; omega
          · rw [hW₃]; congr 1; simp only [List.length_cons]; omega
          · rw [f₃ k a b c d e', f₂ k a b c, hS₁]
            simp [update_of_ne a, update_of_ne b, update_of_ne c, update_of_ne d, update_of_ne e']
        · obtain ⟨v₃, S₃, r₃, hO₃⟩ := ih2 (by simp at h; omega)
          have rr := ((r₁.trans r₂).le le_rfl).trans r₃
          refine ⟨v₃, S₃, rr.mono ?_, ?_⟩
          · rw [hlen]; simp only [List.length_reverse]; omega
          · rw [hO₃, f₂ _ (by decide) (by decide) (by decide), hS₁]; simp

-- Literals beyond the first, summed over clauses: $\sum_C (|C| - 1)$.
def wsum (φ : CNF) : ℕ := (φ.map fun C => C.length - 1).sum

theorem clRev_rev_flatMap (C : CNFClause) :
    (C.reverse.flatMap Check.litRev).reverse ++ [.cl] = clauseToks C := by
  rw [← List.reverse_reverse (clauseToks C), Check.clauseToks_reverse]
  simp [Check.clRev]

theorem take_succ_all (φ : CNF) (j : ℕ) (hj : j < φ.length) :
    (φ.take (j + 1)).all goodC = ((φ.take j).all goodC && goodC φ[j]) := by
  rw [List.take_succ_eq_append_getElem hj, List.all_append]; simp

theorem drop_eq_cons (φ : CNF) (j : ℕ) (hj : j < φ.length) : φ.drop j = φ[j] :: φ.drop (j + 1) :=
  (List.getElem_cons_drop hj).symm

-- One clause of the validation. From the validation label after the marker of clause $j$, with that
-- clause's literals above the tokens of the clauses before it on `T`, the machine either reaches
-- the bad label (when the clause has more than three literals), or reaches the validation label
-- after its literals, with `T` holding the tokens of the clauses before it, `F` and `G` the tokens
-- of the clauses from $j$ on and the counters advanced. The output is not touched.
theorem vclause_step (φ : CNF) (j : ℕ) (hj : j < φ.length) (v : Bool) (S : ∀ k, List (Γ k))
    (hT : S .T = φ[j].reverse.flatMap Check.litRev ++ (φ.take j).reverse.flatMap Check.clRev)
    (hF : S .F = .cl :: (φ.drop (j + 1)).flatMap clauseToks)
    (hG : S .G = .cl :: (φ.drop (j + 1)).flatMap clauseToks)
    (hL : S .Lc = cnt Sym.cl (φ.drop (j + 1)).flatten.length)
    (hW : S .Wc = cnt Sym.cl (wsum (φ.drop (j + 1)))) :
    (3 < φ[j].length → ∃ v' S', RunLe prog (2 * (φ[j].reverse.flatMap Check.litRev).length + 1)
      ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), v', S'⟩ ∧ S' .O = S .O) ∧
    (∀ h : φ[j].length ≤ 3, ∃ v' S', RunLe prog (2 * (φ[j].reverse.flatMap Check.litRev).length + 1)
      ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v (.vlits ⟨φ[j].length, by omega⟩)), v', S'⟩ ∧
      S' .T = (φ.take j).reverse.flatMap Check.clRev ∧ S' .F = (φ.drop j).flatMap clauseToks ∧
      S' .G = (φ.drop j).flatMap clauseToks ∧ S' .Lc = cnt Sym.cl (φ.drop j).flatten.length ∧
      S' .Wc = cnt Sym.cl (wsum (φ.drop j)) ∧
      ∀ k, k ≠ .T → k ≠ .F → k ≠ .G → k ≠ .Lc → k ≠ .Wc → S' k = S k) := by
  have hR : (φ.take j).reverse.flatMap Check.clRev = [] ∨
      ((φ.take j).reverse.flatMap Check.clRev).head? = some .cl := by
    cases h : (φ.take j).reverse with
    | nil => left; rfl
    | cons C Cs => right; simp [Check.clRev]
  obtain ⟨h1, h2⟩ := vlits_run _ hR φ[j].reverse 0 (by omega) (φ.drop (j + 1)).flatten.length
    (wsum (φ.drop (j + 1))) v S hT (by simpa using hL) (by simpa using hW)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v', S', r, hO⟩ := h2 (by simp; omega)
    exact ⟨v', S', r, hO⟩
  · obtain ⟨v', S', r, hT', hF', hG', hL', hW', f'⟩ := h1 (by simp; omega)
    have e : (⟨0 + φ[j].reverse.length, by simp; omega⟩ : Fin 4) = ⟨φ[j].length, by omega⟩ := by
      ext; simp
    rw [e] at r
    have hd := drop_eq_cons φ j hj
    refine ⟨v', S', r, hT', ?_, ?_, ?_, ?_, f'⟩
    · rw [hF', hF, hd, List.flatMap_cons, ← clRev_rev_flatMap]; simp
    · rw [hG', hG, hd, List.flatMap_cons, ← clRev_rev_flatMap]; simp
    · rw [hL', hd]
      simp only [List.flatten_cons, List.length_append, List.length_reverse, Nat.add_zero]
      congr 1; omega
    · rw [hW', hd]
      simp only [wsum, List.map_cons, List.sum_cons, List.length_reverse, Nat.zero_add]
      congr 1; omega

theorem clRev_take_succ (φ : CNF) (j : ℕ) (hj : j < φ.length) :
    (φ.take (j + 1)).reverse.flatMap Check.clRev =
      .cl :: (φ[j].reverse.flatMap Check.litRev ++ (φ.take j).reverse.flatMap Check.clRev) := by
  rw [List.take_succ_eq_append_getElem hj]
  simp only [List.reverse_append, List.reverse_singleton, List.flatMap_cons,
    Check.clRev, List.cons_append, List.nil_append]

-- Validating the clauses. From the validation label after the marker of clause $j$ (the clauses are
-- met last first), with the literals of clause $j$ and the tokens of the clauses before it on `T`,
-- `F` and `G` holding a clause marker above the tokens of the clauses after $j$ in reading order,
-- and the counters `Lc`, `Mc`, `Wc` holding the literals after clause $j$, the clauses from $j$ on
-- and `wsum` of the clauses after $j$: if the first $j + 1$ clauses have between one and three
-- literals each, the machine reaches the restoring label with `T` empty, `F` and `G` holding the
-- tokens of $\varphi$, the counters holding $L$, $m$ and `wsum φ`; otherwise it reaches the bad
-- label. The output is not touched.
theorem vclauses_run (φ : CNF) : ∀ j (hj : j < φ.length) (v : Bool) (S : ∀ k, List (Γ k)),
    S .T = φ[j].reverse.flatMap Check.litRev ++ (φ.take j).reverse.flatMap Check.clRev →
    S .F = .cl :: (φ.drop (j + 1)).flatMap clauseToks →
    S .G = .cl :: (φ.drop (j + 1)).flatMap clauseToks →
    S .Lc = cnt Sym.cl (φ.drop (j + 1)).flatten.length → S .Mc = cnt Sym.cl (φ.length - j) →
    S .Wc = cnt Sym.cl (wsum (φ.drop (j + 1))) →
    ∃ v' S', RunLe prog (3 * ((φ.take (j + 1)).reverse.flatMap Check.clRev).length + 1)
      ⟨some (.v (.vlits 0)), v, S⟩
      ⟨some (if (φ.take (j + 1)).all goodC then .v .mvG else .v .bad), v', S'⟩ ∧ S' .O = S .O ∧
      ((φ.take (j + 1)).all goodC → S' .T = [] ∧ S' .F = toks φ ∧ S' .G = toks φ ∧
        S' .Lc = cnt Sym.cl φ.flatten.length ∧ S' .Mc = cnt Sym.cl φ.length ∧
        S' .Wc = cnt Sym.cl (wsum φ) ∧
        ∀ k, k ≠ .T → k ≠ .F → k ≠ .G → k ≠ .Lc → k ≠ .Mc → k ≠ .Wc → S' k = S k) := by
  intro j
  induction j with
  | zero =>
      intro hj v S hT hF hG hL hM hW
      obtain ⟨hbig, hsmall⟩ := vclause_step φ 0 hj v S hT hF hG hL hW
      have hlen : ((φ.take 1).reverse.flatMap Check.clRev).length =
          (φ[0].reverse.flatMap Check.litRev).length + 1 := by
        rw [clRev_take_succ φ 0 hj]; simp
      by_cases h3 : 3 < φ[0].length
      · obtain ⟨v', S', r, hO⟩ := hbig h3
        have hg : (φ.take 1).all goodC = false := by
          rw [take_succ_all φ 0 hj]; simp [goodC]; omega
        have rr : RunLe prog (3 * ((φ.take 1).reverse.flatMap Check.clRev).length + 1)
            ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), v', S'⟩ := r.mono (by rw [hlen]; omega)
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact ⟨v', S', rr, hO, by simp⟩
      · obtain ⟨v', S', r, hT', hF', hG', hL', hW', f'⟩ := hsmall (by omega)
        have r₂ := vlits_nil v' S' ⟨φ[0].length, by omega⟩ (by simpa using hT')
        by_cases h0 : φ[0].length = 0
        · have hg : (φ.take 1).all goodC = false := by
            rw [take_succ_all φ 0 hj]; simp [goodC, List.length_eq_zero_iff.1 h0]
          have hk : (⟨φ[0].length, by omega⟩ : Fin 4) = 0 := by ext; simpa using h0
          rw [hk] at r₂ r
          simp only [ite_true] at r₂
          have r₂' : RunLe prog 1 _ _ := r₂.le le_rfl
          have rr : RunLe prog (3 * ((φ.take 1).reverse.flatMap Check.clRev).length + 1)
              ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), true, S'⟩ :=
            (r.trans r₂').mono (by rw [hlen]; omega)
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
          exact ⟨true, S', rr,
            by rw [f' .O (by decide) (by decide) (by decide) (by decide) (by decide)], by simp⟩
        · have hg : (φ.take 1).all goodC = true := by
            rw [take_succ_all φ 0 hj, List.take_zero, List.all_nil, Bool.true_and, goodC_iff]
            omega
          have hk : (⟨φ[0].length, by omega⟩ : Fin 4) ≠ 0 := by
            intro h; exact h0 (by simpa using congrArg Fin.val h)
          rw [ite_eq_right hk] at r₂
          have r₂' : RunLe prog 1 _ _ := r₂.le le_rfl
          have rr : RunLe prog (3 * ((φ.take 1).reverse.flatMap Check.clRev).length + 1)
              ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .mvG), true, S'⟩ :=
            (r.trans r₂').mono (by rw [hlen]; omega)
          simp only [hg, ↓reduceIte]
          refine ⟨true, S', rr,
            by rw [f' .O (by decide) (by decide) (by decide) (by decide) (by decide)], fun _ => ?_⟩
          refine ⟨hT'.trans (by simp), ?_, ?_, ?_, ?_, ?_, fun k a b c d e g => f' k a b c d g⟩
          · rw [hF']; simp [toks]
          · rw [hG']; simp [toks]
          · rw [hL']; simp
          · rw [f' .Mc (by decide) (by decide) (by decide) (by decide) (by decide), hM]; simp
          · rw [hW']; simp
  | succ j ih =>
      intro hj v S hT hF hG hL hM hW
      obtain ⟨hbig, hsmall⟩ := vclause_step φ (j + 1) hj v S hT hF hG hL hW
      have hlen : ((φ.take (j + 2)).reverse.flatMap Check.clRev).length =
          (φ[j + 1].reverse.flatMap Check.litRev).length + 1 +
            ((φ.take (j + 1)).reverse.flatMap Check.clRev).length := by
        rw [clRev_take_succ φ (j + 1) hj]; simp; omega
      by_cases h3 : 3 < φ[j + 1].length
      · obtain ⟨v', S', r, hO⟩ := hbig h3
        have hg : (φ.take (j + 2)).all goodC = false := by
          rw [take_succ_all φ (j + 1) hj]; simp [goodC]; omega
        have rr : RunLe prog (3 * ((φ.take (j + 2)).reverse.flatMap Check.clRev).length + 1)
            ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), v', S'⟩ := r.mono (by rw [hlen]; omega)
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact ⟨v', S', rr, hO, by simp⟩
      · obtain ⟨v', S', r, hT', hF', hG', hL', hW', f'⟩ := hsmall (by omega)
        rw [clRev_take_succ φ j (by omega)] at hT'
        by_cases h0 : φ[j + 1].length = 0
        · have hg : (φ.take (j + 2)).all goodC = false := by
            rw [take_succ_all φ (j + 1) hj]
            simp [goodC, List.length_eq_zero_iff.1 h0]
          have hk : (⟨φ[j + 1].length, by omega⟩ : Fin 4) = 0 := by ext; simpa using h0
          have r₂ := vlits_cl0 v' S' _ hT'
          have r₂' : RunLe prog 1 _ _ := r₂.le le_rfl
          rw [hk] at r
          have rr : RunLe prog (3 * ((φ.take (j + 2)).reverse.flatMap Check.clRev).length + 1)
              ⟨some (.v (.vlits 0)), v, S⟩ ⟨some (.v .bad), true, S'⟩ :=
            (r.trans r₂').mono (by rw [hlen]; omega)
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
          exact ⟨true, S', rr,
            by rw [f' .O (by decide) (by decide) (by decide) (by decide) (by decide)], by simp⟩
        · have hk : (⟨φ[j + 1].length, by omega⟩ : Fin 4) ≠ 0 := by
            intro h; exact h0 (by simpa using congrArg Fin.val h)
          have r₂ := vlits_cl v' S' _ hk _ hT'
          have r₂' : RunLe prog 1 _ _ := r₂.le le_rfl
          set S₂ := update (update (update (update S' .T (φ[j].reverse.flatMap Check.litRev ++
            (φ.take j).reverse.flatMap Check.clRev)) .F (.cl :: S' .F)) .G (.cl :: S' .G)) .Mc
              (.cl :: S' .Mc) with hS₂
          obtain ⟨v₃, S₃, r₃, hO₃, hfin⟩ := ih (by omega) true S₂ (by simp [hS₂])
            (by simp [hS₂, hF'])
            (by simp [hS₂, hG'])
            (by rw [hS₂, update_of_ne (by decide), update_of_ne (by decide),
                update_of_ne (by decide), update_of_ne (by decide), hL'])
            (by rw [hS₂, update_self, f' .Mc (by decide) (by decide) (by decide) (by decide)
                  (by decide), hM]
                simp only [cnt, ← List.replicate_succ]; congr 1; omega)
            (by rw [hS₂, update_of_ne (by decide), update_of_ne (by decide),
                update_of_ne (by decide), update_of_ne (by decide), hW'])
          have hgj : (φ.take (j + 2)).all goodC = (φ.take (j + 1)).all goodC := by
            rw [take_succ_all φ (j + 1) hj]
            have : goodC φ[j + 1] = true := (goodC_iff _).2 ⟨by omega, by omega⟩
            rw [this, Bool.and_true]
          have rr := (r.trans r₂').trans r₃
          rw [hgj]
          refine ⟨v₃, S₃, rr.mono (by rw [hlen]; omega), ?_, ?_⟩
          · rw [hO₃, hS₂]
            simp [f' .O (by decide) (by decide) (by decide) (by decide) (by decide)]
          · intro hall
            obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hfin hall
            refine ⟨a1, a2, a3, a4, a5, a6, fun k a b c d e g => ?_⟩
            rw [a7 k a b c d e g, hS₂]
            simp [update_of_ne a, update_of_ne b, update_of_ne c, update_of_ne e,
              f' k a b c d g]

/-! ### The whole machine -/

theorem toks_eq_items (φ : CNF) : toks φ = (items φ).flatMap fTok := by
  simp only [toks, items, List.flatMap_assoc]
  apply List.flatMap_congr
  intro C _
  simp only [clauseToks, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  rfl

theorem length_toks_ge (φ : CNF) : φ.flatten.length + φ.length ≤ (toks φ).length := by
  induction φ with
  | nil => simp
  | cons C φ ih =>
      have h : C.length ≤ (C.flatMap litToks).length := by
        induction C with
        | nil => simp
        | cons l C ihC => simp [litToks]; omega
      simp only [toks, List.flatMap_cons, List.length_append, clauseToks, List.flatten_cons,
        List.length_cons] at ih ⊢
      omega

theorem wsum_le (φ : CNF) : wsum φ ≤ φ.flatten.length := by
  induction φ with
  | nil => simp [wsum]
  | cons C φ ih => simp only [wsum, List.map_cons, List.sum_cons, List.flatten_cons,
      List.length_append] at ih ⊢; omega

theorem wsum_eq (φ : CNF) (h : clausesOk φ = true) : wsum φ = φ.flatten.length - φ.length := by
  induction φ with
  | nil => simp [wsum]
  | cons C φ ih =>
      simp only [clausesOk, List.all_cons, Bool.and_eq_true] at h
      have hC : 1 ≤ C.length := ((goodC_iff C).1 (by rw [goodC, Bool.and_eq_true]; exact h.1)).1
      have := ih h.2
      have hle := length_toks_ge φ
      have hw := wsum_le φ
      simp only [wsum, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        List.length_cons] at this hw ⊢
      have hφl : φ.length ≤ φ.flatten.length := by
        clear ih this hw hle
        induction φ with
        | nil => simp
        | cons D ψ ihD =>
            simp only [List.all_cons, Bool.and_eq_true] at h
            have hD : 1 ≤ D.length :=
              ((goodC_iff D).1 (by rw [goodC, Bool.and_eq_true]; exact h.2.1)).1
            simp only [List.flatten_cons, List.length_append, List.length_cons]
            have := ihD ⟨h.1, h.2.2⟩
            omega
      omega

theorem bitEncode_x3c (φ : CNF) :
    bitEncode (x3cOfCNF φ) = delimit (encodeNat (2 * (occs φ).length)) ++
      (List.range (occs φ).length).flatMap (occBlk φ) ++
      (List.range ((occs φ).length - φ.length)).flatMap
        (fun w => (List.range (occs φ).length).flatMap
          (wBlk (occs φ).length φ.length w)) := by
  have h1 : ((List.range (occs φ).length).flatMap fun o =>
      [varTriple φ o false, varTriple φ o true, clauseTriple φ o]).flatMap blk =
      (List.range (occs φ).length).flatMap (occBlk φ) := by
    rw [List.flatMap_assoc]; rfl
  have h2 : ((List.range ((occs φ).length - φ.length)).flatMap fun w =>
      (List.range (occs φ).length).flatMap fun o =>
        [wasteTriple φ w o false, wasteTriple φ w o true]).flatMap blk =
      (List.range ((occs φ).length - φ.length)).flatMap
        (fun w => (List.range (occs φ).length).flatMap (wBlk (occs φ).length φ.length w)) := by
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro w _
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro o _
    simp [wBlk, wasteTriple]
  rw [x3cOfCNF, bitEncode_pair, x3cTriples, List.flatMap_append, h1, h2, List.append_assoc]

-- From the filler set-up to the exit. From the filler set-up label with the reversed tokens of an
-- accepted formula $\varphi$ on `T`, its tokens on `F`, the counters `Lc`, `Mc`, `Wc` holding $L$,
-- $m$ and `wsum φ`, and every other stack empty, the machine reaches the exit label within the step
-- bound of the statement with the encoding of the construction for $\varphi$ on `O`.
theorem tail_run (φ : CNF) (N : ℕ) (hok : clausesOk φ = true) (hN : (toks φ).length ≤ N)
    (v : Bool) (S : ∀ k, List (Γ k)) (hT : S .T = (toks φ).reverse) (hF : S .F = toks φ)
    (hL : S .Lc = cnt Sym.cl (occs φ).length) (hM : S .Mc = cnt Sym.cl φ.length)
    (hW : S .Wc = cnt Sym.cl (wsum φ))
    (h0 : ∀ k, k ≠ .T → k ≠ .F → k ≠ .Lc → k ≠ .Mc → k ≠ .Wc → S k = []) :
    ∃ v' S', RunLe prog (N * (N * (280 * N + 161) + N + 3) + N * (N * (2 * N + 400) + 300) +
        40 * N + 40) ⟨some (.w .wsIA), v, S⟩ ⟨some (.q .done), v', S'⟩ ∧
      S' .O = bitEncode (x3cOfCNF φ) := by
  set L := (occs φ).length with hLdef
  set m := φ.length with hm
  set W := wsum φ with hWdef
  have hLf : φ.flatten.length = L := (length_occs_eq φ).symm
  have hLm : L + m ≤ N := by have := length_toks_ge φ; omega
  have hWL : W ≤ L := by have := wsum_le φ; omega
  have hWe : W = L - m := by rw [hWdef, wsum_eq φ hok, hLf]
  have z : ∀ k, k ≠ .T → k ≠ .F → k ≠ .Lc → k ≠ .Mc → k ≠ .Wc → S k = [] := h0
  have zOw : S .Ow = [] := z .Ow (by decide) (by decide) (by decide) (by decide) (by decide)
  have zTmp : S .Tmp = [] := z .Tmp (by decide) (by decide) (by decide) (by decide) (by decide)
  have zWd : S .Wd = [] := z .Wd (by decide) (by decide) (by decide) (by decide) (by decide)
  have zOc : S .Oc = [] := z .Oc (by decide) (by decide) (by decide) (by decide) (by decide)
  have zCc : S .Cc = [] := z .Cc (by decide) (by decide) (by decide) (by decide) (by decide)
  have zNx : S .Nx = [] := z .Nx (by decide) (by decide) (by decide) (by decide) (by decide)
  have zV : S .V = [] := z .V (by decide) (by decide) (by decide) (by decide) (by decide)
  have zH : S .H = [] := z .H (by decide) (by decide) (by decide) (by decide) (by decide)
  have zBt : S .Bt = [] := z .Bt (by decide) (by decide) (by decide) (by decide) (by decide)
  have zOd : S .Od = [] := z .Od (by decide) (by decide) (by decide) (by decide) (by decide)
  have zO : S .O = [] := z .O (by decide) (by decide) (by decide) (by decide) (by decide)
  have zA : S .A = [] := z .A (by decide) (by decide) (by decide) (by decide) (by decide)
  have zE : S .E = [] := z .E (by decide) (by decide) (by decide) (by decide) (by decide)
  have zX : S .X = [] := z .X (by decide) (by decide) (by decide) (by decide) (by decide)
  have zY : S .Y = [] := z .Y (by decide) (by decide) (by decide) (by decide) (by decide)
  have zP : S .P = [] := z .P (by decide) (by decide) (by decide) (by decide) (by decide)
  have zR : S .R = [] := z .R (by decide) (by decide) (by decide) (by decide) (by decide)
  have zFb : S .Fb = [] := z .Fb (by decide) (by decide) (by decide) (by decide) (by decide)
  have zG : S .G = [] := z .G (by decide) (by decide) (by decide) (by decide) (by decide)
  -- copy L into Ow
  have r₁ := copy_run (M := prog) (l₁ := .w .wsIA) (l₂ := .w .wsIB) (next := .w .wsH) (a := .Lc)
    (c := .Ow) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl (by decide)
    (by decide) (by decide) L 0 v S hL (by rw [zOw]; rfl) zTmp
  set S₁ := update S .Ow (cnt Sym.cl (L + 0)) with hS₁
  have e₁ : ∀ k, k ≠ .Ow → S₁ k = S k := fun k hk => by rw [hS₁, update_of_ne hk]
  obtain ⟨S₂, r₂, hO₂, hWc₂, hWd₂, hOw₂, hOd₂, f₂⟩ := wsOuter_run L m W N (by omega) (by omega)
    (by omega) (Flag.tag false) S₁ (by rw [e₁ _ (by decide), hL]) (by rw [e₁ _ (by decide), hM])
    (by rw [e₁ _ (by decide), hW]) (by rw [e₁ _ (by decide), zWd]) (by rw [e₁ _ (by decide), zOc])
    (by rw [e₁ _ (by decide), zCc]) (by rw [e₁ _ (by decide), zNx]) (by rw [e₁ _ (by decide), zV])
    (by rw [e₁ _ (by decide), zH]) (by rw [e₁ _ (by decide), zBt]) (by rw [e₁ _ (by decide), zTmp])
    (by rw [hS₁, update_self]; rfl) (by rw [e₁ _ (by decide), zOd])
  have e₂ : ∀ k, k ≠ .O → k ≠ .Wc → k ≠ .Wd → k ≠ .Ow → k ≠ .Od → S₂ k = S k :=
    fun k a b c d e => by rw [f₂ k a b c d e, e₁ k d]
  have e₂' : ∀ k, k ≠ .O → k ≠ .Wc → k ≠ .Wd → k ≠ .Ow → k ≠ .Od → k ≠ .T → k ≠ .F → k ≠ .Lc →
      k ≠ .Mc → S₂ k = [] := fun k a b c d e g h i j => by rw [e₂ k a b c d e, z k g h i j b]
  -- copy L into Oc and m into Cc
  have r₃ := copy_run (M := prog) (l₁ := .w .wkIA) (l₂ := .w .wkIB) (next := .w .wkIC) (a := .Lc)
    (c := .Oc) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl (by decide)
    (by decide) (by decide) L 0 (Flag.tag false) S₂
    (by rw [e₂ _ (by decide) (by decide) (by decide) (by decide) (by decide), hL])
    (by rw [e₂ _ (by decide) (by decide) (by decide) (by decide) (by decide), zOc]; rfl)
    (by rw [e₂ _ (by decide) (by decide) (by decide) (by decide) (by decide), zTmp])
  set S₃ := update S₂ .Oc (cnt Sym.cl (L + 0)) with hS₃
  have r₄ := copy_run (M := prog) (l₁ := .w .wkIC) (l₂ := .w .wkID) (next := .k .wStart)
    (a := .Mc) (c := .Cc) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl
    (by decide) (by decide) (by decide) m 0 (Flag.tag false) S₃
    (by rw [hS₃, update_of_ne (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
          (by decide), hM])
    (by rw [hS₃, update_of_ne (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
          (by decide), zCc]; rfl)
    (by rw [hS₃, update_of_ne (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
          (by decide), zTmp])
  set S₄ := update S₃ .Cc (cnt Sym.cl (m + 0)) with hS₄
  have e₄ : ∀ k, k ≠ .Oc → k ≠ .Cc → S₄ k = S₂ k := fun k a b => by
    rw [hS₄, update_of_ne b, hS₃, update_of_ne a]
  have hws : WS φ W S₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e₄ _ (by decide) (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
        (by decide), hL]
    · rw [e₄ _ (by decide) (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
        (by decide), hM]
    · rw [e₄ _ (by decide) (by decide), hWc₂]
    · rw [e₄ _ (by decide) (by decide), hOw₂]
    · rw [e₄ _ (by decide) (by decide), e₂' _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [e₄ _ (by decide) (by decide), e₂' _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [e₄ _ (by decide) (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
        (by decide), hF, toks_eq_items]
    all_goals
      rw [e₄ _ (by decide) (by decide), e₂' _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)]
  have htake : φ.take φ.length = φ := List.take_length
  obtain ⟨v₅, S₅, r₅, hO₅, f₅⟩ := walk_run φ W N (by rw [← toks_eq_items]; exact hN) (by omega)
    (by omega) φ.length le_rfl (Flag.tag false) S₄
    (by rw [e₄ _ (by decide) (by decide), e₂ _ (by decide) (by decide) (by decide) (by decide)
          (by decide), hT, htake, Check.toks_reverse])
    (by rw [hS₄, update_of_ne (by decide), hS₃, update_self, htake, hLf]; rfl)
    (by rw [hS₄, update_self]; rfl)
    hws
  rw [htake, hLf] at hO₅ r₅
  -- q = 2L into V, then its binary block
  have g₅ : ∀ k, k ≠ .T → k ≠ .O → k ≠ .Oc → k ≠ .Cc → S₅ k = S₄ k := f₅
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17⟩ := hws
  have r₆ := copy_run (M := prog) (l₁ := .q .qA1) (l₂ := .q .qB1) (next := .q .qA2) (a := .Lc)
    (c := .V) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl (by decide)
    (by decide) (by decide) L 0 v₅ S₅
    (by rw [g₅ _ (by decide) (by decide) (by decide) (by decide), w1])
    (by rw [g₅ _ (by decide) (by decide) (by decide) (by decide), w14]; rfl)
    (by rw [g₅ _ (by decide) (by decide) (by decide) (by decide), w17])
  set S₆ := update S₅ .V (cnt Sym.cl (L + 0)) with hS₆
  have r₇ := copy_run (M := prog) (l₁ := .q .qA2) (l₂ := .q .qB2) (next := .h none .hv)
    (a := .Lc) (c := .V) (t := .Tmp) (ua := Sym.cl) (uc := Sym.cl) (ut := Sym.cl) rfl rfl
    (by decide) (by decide) (by decide) L (L + 0) (Flag.tag false) S₆
    (by rw [hS₆, update_of_ne (by decide), g₅ _ (by decide) (by decide) (by decide) (by decide),
          w1])
    (by rw [hS₆, update_self])
    (by rw [hS₆, update_of_ne (by decide), g₅ _ (by decide) (by decide) (by decide) (by decide),
          w17])
  set S₇ := update S₆ .V (cnt Sym.cl (L + (L + 0))) with hS₇
  obtain ⟨v₈, S₈, r₈, hO₈⟩ := numQ_run (L + (L + 0)) (Flag.tag false) S₇ (by rw [hS₇, update_self])
    (by rw [hS₇, update_of_ne (by decide), hS₆, update_of_ne (by decide),
          g₅ _ (by decide) (by decide) (by decide) (by decide), w15])
    (by rw [hS₇, update_of_ne (by decide), hS₆, update_of_ne (by decide),
          g₅ _ (by decide) (by decide) (by decide) (by decide), w16])
  have hc1 : W * (N * (280 * N + 161) + N + 3) ≤ N * (N * (280 * N + 161) + N + 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hc2 : L * (N * (2 * N + 400) + 300) ≤ N * (N * (2 * N + 400) + 300) :=
    Nat.mul_le_mul_right _ (by omega)
  have rr := (((((((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl)).trans (r₄.le le_rfl)).trans
    r₅).trans (r₆.le le_rfl)).trans (r₇.le le_rfl)).trans r₈
  refine ⟨v₈, S₈, rr.mono ?_, ?_⟩
  · clear_value L m W
    omega
  · rw [hO₈, hS₇, update_of_ne (by decide), hS₆, update_of_ne (by decide), hO₅, hS₄,
      update_of_ne (by decide), hS₃, update_of_ne (by decide), hO₂, hS₁, update_of_ne (by decide),
      zO, bitEncode_x3c, ← hLdef, ← hm, ← hWe, show L + (L + 0) = 2 * L by omega]
    simp only [List.append_nil, List.append_assoc]

/-- **The emitter's output.** For a CNF formula $\varphi$: the encoding of the fixed
yes-instance when $\varphi$ has no clauses, of the construction when every clause has between one
and three literals, and of the fixed no-instance otherwise.

Source: derived here. -/
def gX (φ : CNF) : List Bool :=
  bitEncode (if φ.isEmpty then yesX3C else if clausesOk φ then x3cOfCNF φ else noX3C)

theorem clausesOk_eq_all (φ : CNF) : clausesOk φ = φ.all goodC := rfl

/-- **Running the exact-cover emitter machine.** Started at its start label with the reversed
tokens of a CNF formula $\varphi$ on `T` and every other stack empty, the machine reaches its exit
label within $400 (n + 1)^3$ steps, $n$ the number of tokens, with `gX φ` on `O`.

Source: derived here. -/
theorem run (φ : CNF) (v : Bool) (S : ∀ k, List (Γ k)) (hT : S .T = (toks φ).reverse)
    (hO : S .O = []) (h0 : ∀ k, k ≠ .T → k ≠ .O → S k = []) :
    ∃ v' S', RunLe prog (400 * ((toks φ).length + 1) ^ 3) ⟨some (.v .start), v, S⟩
      ⟨some (.q .done), v', S'⟩ ∧ S' .O = gX φ := by
  set n := (toks φ).length with hn
  rcases φ.eq_nil_or_concat' with rfl | ⟨ψ, C, hψ⟩
  · have r₁ := start_nil v S (by rw [hT]; rfl)
    have r₂ := emit_run (M := prog) (self := .v .yes) (next := .q .done) (k := .O)
      (xs := (bitEncode yesX3C).reverse) rfl true S
    refine ⟨true, _, (r₁.trans r₂).le ?_, ?_⟩
    · have : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    · simp [gX, hO]
  · have hne : φ ≠ [] := by rw [hψ]; simp
    have hpos : 0 < φ.length := List.length_pos_iff.2 hne
    obtain ⟨j, hj1⟩ : ∃ j, j + 1 = φ.length := ⟨φ.length - 1, by omega⟩
    have hjl : j < φ.length := by omega
    have htk : φ.take (j + 1) = φ := by rw [hj1]; exact List.take_length
    have hT' : S .T = .cl :: (φ[j].reverse.flatMap Check.litRev ++
        (φ.take j).reverse.flatMap Check.clRev) := by
      rw [hT, Check.toks_reverse, ← clRev_take_succ φ j hjl, htk]
    have r₁ := start_cl v S _ hT'
    set S₁ := update (update (update (update S .T (φ[j].reverse.flatMap Check.litRev ++
      (φ.take j).reverse.flatMap Check.clRev)) .F (.cl :: S .F)) .G (.cl :: S .G)) .Mc
        (.cl :: S .Mc) with hS₁
    have g₁ : ∀ k, k ≠ .T → k ≠ .F → k ≠ .G → k ≠ .Mc → S₁ k = S k := fun k a b c d => by
      rw [hS₁, update_of_ne d, update_of_ne c, update_of_ne b, update_of_ne a]
    have hdrop : φ.drop (j + 1) = [] := by rw [hj1]; exact List.drop_length
    have zF : S .F = [] := h0 _ (by decide) (by decide)
    have zG : S .G = [] := h0 _ (by decide) (by decide)
    have zMc : S .Mc = [] := h0 _ (by decide) (by decide)
    have zLc : S .Lc = [] := h0 _ (by decide) (by decide)
    have zWc : S .Wc = [] := h0 _ (by decide) (by decide)
    obtain ⟨v₂, S₂, r₂, hO₂, hfin⟩ := vclauses_run φ j hjl false S₁
      (by rw [hS₁]; simp)
      (by rw [hS₁]; simp [zF, hdrop])
      (by rw [hS₁]; simp [zG, hdrop])
      (by rw [g₁ _ (by decide) (by decide) (by decide) (by decide), zLc, hdrop]; rfl)
      (by rw [hS₁, update_self, zMc, ← hj1, Nat.add_sub_cancel_left]; rfl)
      (by rw [g₁ _ (by decide) (by decide) (by decide) (by decide), zWc, hdrop]; rfl)
    rw [htk, ← clausesOk_eq_all] at r₂ hfin
    have hlenT : (φ.reverse.flatMap Check.clRev).length = n := by
      rw [← Check.toks_reverse, List.length_reverse]
    rw [hlenT] at r₂
    have hnempty : φ.isEmpty = false := by simpa using hne
    cases hok : clausesOk φ with
    | false =>
        simp only [hok, Bool.false_eq_true, ↓reduceIte] at r₂
        have r₃ := emit_run (M := prog) (self := .v .bad) (next := .q .done) (k := .O)
          (xs := (bitEncode noX3C).reverse) rfl v₂ S₂
        refine ⟨v₂, _, ((r₁.le le_rfl).trans (r₂.trans (r₃.le le_rfl))).mono ?_, ?_⟩
        · ring_nf; omega
        · simp [gX, hnempty, hok, hO₂, hS₁, hO]
    | true =>
        simp only [hok, ↓reduceIte] at r₂
        obtain ⟨hT₂, hF₂, hG₂, hL₂, hM₂, hW₂, f₂⟩ := hfin hok
        obtain ⟨v₃, S₃, r₃, hG₃, hT₃, f₃⟩ := mvG_run (toks φ) (fun s hs => by
          obtain ⟨C, -, hC⟩ := List.mem_flatMap.1 hs
          simp only [clauseToks, List.mem_append, List.mem_flatMap, List.mem_singleton] at hC
          rcases hC with ⟨l, -, hl⟩ | rfl
          · simp only [litToks, List.mem_append, List.mem_map, List.mem_singleton] at hl
            rcases hl with ⟨b, -, rfl⟩ | rfl <;> rfl
          · rfl) v₂ S₂ hG₂
        obtain ⟨v₄, S₄, r₄, hO₄⟩ := tail_run φ n hok le_rfl v₃ S₃
          (by rw [hT₃, hT₂, List.append_nil])
          (by rw [f₃ _ (by decide) (by decide), hF₂])
          (by rw [f₃ _ (by decide) (by decide), hL₂, length_occs_eq])
          (by rw [f₃ _ (by decide) (by decide), hM₂])
          (by rw [f₃ _ (by decide) (by decide), hW₂])
          (fun k a b c d e => by
            by_cases hG : k = .G
            · subst hG; exact hG₃
            rw [f₃ k hG a, f₂ k a b hG c d e]
            by_cases hMc : k = .Mc
            · exact absurd hMc d
            rw [g₁ k a b hG d]
            by_cases hk : k = .O
            · subst hk; exact hO
            exact h0 k a hk)
        refine ⟨v₄, S₄, (((r₁.le le_rfl).trans r₂).trans ((r₃.le le_rfl).trans r₄)).mono ?_, ?_⟩
        · have hmvg : (toks φ).length = n := rfl
          rw [hmvg]
          ring_nf; omega
        · rw [hO₄]; simp [gX, hnempty, hok]

instance instFintypeΓ (k : K) : Fintype (Γ k) := by
  cases k <;> infer_instance

/-- **The exact-cover emitter for the tokenize-then-emit host.** The emitter given by the
exact-cover machine, from its start label to its exit label, with token stack `T`, output stack
`O`, output map `gX`, the encoding of the fixed no-instance on undecodable input and step bound
$400 (n + 1)^3$.

Source: derived here. -/
abbrev emitter : Emitter where
  K := K
  Γ := Γ
  L := Lab
  prog := prog
  start := .v .start
  done := .q .done
  start_ne_done := by decide
  prog_done := rfl
  cT := .T
  cO := .O
  cT_ne_cO := by decide
  iT := Equiv.refl _
  eO := Equiv.refl _
  g := gX
  noOut := bitEncode noX3C
  B n := 400 * (n + 1) ^ 3
  B_mono a b h := by dsimp only; gcongr
  run φ v St hT hO h0 := by
    obtain ⟨v', S', r, h⟩ := run φ v St (by simpa using hT) hO h0
    exact ⟨v', S', r, by simpa using h⟩

theorem out_emitter (x : List Bool) : TokThen.out emitter x = reduceX3C x := by
  unfold TokThen.out reduceX3C reduceX3CData
  cases decodeCNF x <;> rfl

end Cslib.Complexity.Karp.EmitX3C
