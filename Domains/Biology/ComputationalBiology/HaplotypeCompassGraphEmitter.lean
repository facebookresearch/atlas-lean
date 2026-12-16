/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitPatterns
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphRowRun
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-! # The concrete graph-to-MWER printing program

Graph numbers are read in unary. Every endpoint is checked before a loop is ignored.
The fixed fragment tables invoke the row printer on restored unary counters. Output is
accumulated in reverse until all input has been validated. Only then does the program emit
its budget, rows, and width, using the existing canonical unary-to-binary converter.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.SatVerifier Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding

/-- Main input/output, unary counters, row scratch, comparison scratch,
and private converter keys. -/
inductive K
  | X | O | W | L | R | T | A | B | C | Z
  | N | Nr | Vb | U | Ub | V | Vbe | Kb | Zero | Hc | Sc
  | un (k : EmitSS.K)
  deriving DecidableEq

instance : Fintype K :=
  ⟨{.X, .O, .W, .L, .R, .T, .A, .B, .C, .Z, .N, .Nr, .Vb, .U, .Ub,
      .V, .Vbe, .Kb, .Zero, .Hc, .Sc} ∪ Finset.univ.image K.un, by
    intro k
    cases k <;> simp⟩

/-- The input uses tokenized bits, the converter retains its own alphabets, and other stacks
use Boolean counter units, row markers, or output bits according to their role. -/
@[reducible] def Γ : K → Type
  | .X => Sym
  | .un k => EmitSS.Γ k
  | _ => Bool

instance : (k : K) → Fintype (Γ k)
  | .X => inferInstanceAs (Fintype Sym)
  | .un k => (UnaryNat.component true).finΓ k
  | .O | .W | .L | .R | .T | .A | .B | .C | .Z | .N | .Nr | .Vb | .U | .Ub |
      .V | .Vbe | .Kb | .Zero | .Hc | .Sc => inferInstanceAs (Fintype Bool)

/-- Endpoint-counter preparation has a copy, restoration, and constant-offset phase. -/
inductive Prep | copy | restore | offset
  deriving DecidableEq

instance : Fintype Prep := ⟨{.copy, .restore, .offset}, by intro p; cases p <;> simp⟩

/-- The first two comparisons validate endpoints; only the last comparison detects a valid loop. -/
inductive Comparison | firstBound | secondBound | loop
  deriving DecidableEq

instance : Fintype Comparison :=
  ⟨{.firstBound, .secondBound, .loop}, by intro c; cases c <;> simp⟩

/-- Restore the two counters consumed by a comparison, one scratch stack at a time. -/
inductive Restore | first | second
  deriving DecidableEq

instance : Fintype Restore := ⟨{.first, .second}, by intro r; cases r <;> simp⟩

/-- All control labels contain only finite patterns, phases, and embedded component labels. -/
inductive Lab
  | readN | vertexLoop | vertexNext | edgeRead (first : Bool) | secondRead
  | prepare (p : Pattern) (s : Side) (phase : Prep)
  | row (p : Pattern) (l : EmitRow.Lab) | clear (p : Pattern) (s : Side)
  | compare (c : Comparison) | restore (c : Comparison) (o : Ordering) (r : Restore)
  | addBudget | clearEdge (i : Fin 4)
  | finishBudget | budget (l : UnaryNat.Lab) | finishSeparator | finishRows
  | finishWidth | width (l : UnaryNat.Lab) | done
  deriving DecidableEq

-- A finite code space for labels avoids repeatedly normalizing large image unions.
abbrev LabCode := Fin 10 ⊕ Bool ⊕ Comparison ⊕ Fin 4 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab ⊕
  (Pattern × Side × Prep) ⊕ (Pattern × EmitRow.Lab) ⊕ (Pattern × Side) ⊕
  (Comparison × Ordering × Restore)

def decodeLabel : LabCode → Lab
  | .inl i => match i.val with
      | 0 => .readN | 1 => .vertexLoop | 2 => .vertexNext | 3 => .secondRead
      | 4 => .addBudget | 5 => .finishBudget | 6 => .finishSeparator | 7 => .finishRows
      | 8 => .finishWidth | _ => .done
  | .inr (.inl x) => .edgeRead x
  | .inr (.inr (.inl x)) => .compare x
  | .inr (.inr (.inr (.inl x))) => .clearEdge x
  | .inr (.inr (.inr (.inr (.inl x)))) => .budget x
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .width x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .prepare x.1 x.2.1 x.2.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => .row x.1 x.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => .clear x.1 x.2
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))) =>
      .restore x.1 x.2.1 x.2.2

def encodeLabel : Lab → LabCode
  | .readN => .inl 0 | .vertexLoop => .inl 1 | .vertexNext => .inl 2
  | .secondRead => .inl 3 | .addBudget => .inl 4 | .finishBudget => .inl 5
  | .finishSeparator => .inl 6 | .finishRows => .inl 7 | .finishWidth => .inl 8
  | .done => .inl 9
  | .edgeRead x => .inr (.inl x)
  | .compare x => .inr (.inr (.inl x))
  | .clearEdge x => .inr (.inr (.inr (.inl x)))
  | .budget x => .inr (.inr (.inr (.inr (.inl x))))
  | .width x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
  | .prepare p s r => .inr (.inr (.inr (.inr (.inr (.inr (.inl (p, s, r)))))))
  | .row p l => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p, l))))))))
  | .clear p s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (p, s)))))))))
  | .restore c o r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (c, o, r)))))))))

def labelEquiv : LabCode ≃ Lab where
  toFun := decodeLabel
  invFun := encodeLabel
  left_inv x := by
    rcases x with i | x
    · fin_cases i <;> rfl
    · rcases x with x | x
      · rfl
      · rcases x with x | x
        · rfl
        · rcases x with x | x
          · rfl
          · rcases x with x | x
            · rfl
            · rcases x with x | x
              · rfl
              · rcases x with x | x
                · rfl
                · rcases x with x | x
                  · rfl
                  · rcases x with x | x <;> rfl
  right_inv l := by cases l <;> rfl

instance : Fintype Lab := Fintype.ofEquiv LabCode labelEquiv

/-- The source base counter of an endpoint descriptor. -/
def Origin.key : Origin → K
  | .zero => .Zero | .vertex => .Vb | .edgeLeft => .Ub | .edgeRight => .Vbe

/-- Every origin counter uses true units; the reference origin is permanently empty. -/
def Origin.unit : (o : Origin) → Γ o.key
  | .zero | .vertex | .edgeLeft | .edgeRight => true

/-- The target endpoint counter. -/
def Side.key : Side → K | .left => .L | .right => .R

/-- Both endpoint counters use true units. -/
def Side.unit : (s : Side) → Γ s.key | .left | .right => true

/-- The first counter compared at each comparison site. -/
def Comparison.firstKey : Comparison → K
  | .firstBound => .U | .secondBound => .V | .loop => .U

/-- The second counter compared at each comparison site. -/
def Comparison.secondKey : Comparison → K
  | .firstBound | .secondBound => .N | .loop => .V

/-- Comparison restoration uses the same Boolean unit as its first counter. -/
def Comparison.firstUnit : (c : Comparison) → Γ c.firstKey
  | .firstBound | .secondBound | .loop => true

/-- Comparison restoration uses the same Boolean unit as its second counter. -/
def Comparison.secondUnit : (c : Comparison) → Γ c.secondKey
  | .firstBound | .secondBound | .loop => true

/-- Endpoint-reading counters are cleared after every accepted edge or ignored valid loop. -/
def edgeKey (i : Fin 4) : K :=
  match i.val with | 0 => .U | 1 => .Ub | 2 => .V | _ => .Vbe

/-- The row component is embedded on the eight corresponding Boolean stacks. -/
def rowKey : EmitRow.K → K
  | .W => .W | .L => .L | .R => .R | .T => .T
  | .A => .A | .B => .B | .C => .C | .Z => .Z

/-- Alphabet-preserving row-component stack embedding. -/
def rowEmbedding : SEmb EmitRow.Γ Γ :=
  ⟨rowKey, by intro a b h; cases a <;> cases b <;> simp_all [rowKey],
    fun k => by cases k <;> exact Equiv.refl Bool⟩

/-- Converter input/output share the main input/output, while its work stacks remain private. -/
def unaryKey : EmitSS.K → K
  | .X => .X | .O => .O | k => .un k

/-- The existing unary-to-binary component keeps its actual heterogeneous alphabets. -/
def unaryEmbedding : SEmb EmitSS.Γ Γ :=
  ⟨unaryKey, by intro a b h; cases a <;> cases b <;> simp_all [unaryKey],
    fun k => by cases k <;> exact Equiv.refl _⟩

/-- A row returns to endpoint-counter cleanup instead of halting the main program. -/
def rowLabel (p : Pattern) : EmitRow.Lab → Lab
  | .done => .clear p .left | l => .row p l

/-- A converter returns to its main-program continuation. -/
def unaryLabel (wrap : UnaryNat.Lab → Lab) (next : Lab) : UnaryNat.Lab → Lab
  | .done => next | l => wrap l

/-- Continue a fixed pattern table, then advance the vertex or clear the accepted edge. -/
def afterPattern (p : Pattern) : Lab :=
  match p.next, p with
  | some q, _ => .prepare q .left .copy
  | none, .vertex _ => .vertexNext
  | none, .edge _ => .clearEdge 0

/-- Endpoint comparisons must both be strictly below `n` before loop detection can proceed. -/
def afterComparison : Comparison → Ordering → Lab
  | .firstBound, .lt => .compare .secondBound
  | .secondBound, .lt => .compare .loop
  | .loop, .eq => .clearEdge 0
  | .loop, _ => .addBudget
  | _, _ => .done

def go (l : Lab) : TM2.Stmt Γ Lab Bool := .goto fun _ => l

def readBit (onEmpty onTrue onFalse : TM2.Stmt Γ Lab Bool) : TM2.Stmt Γ Lab Bool :=
  .peek .X (fun _ o => o.isNone) <| .branch id onEmpty <|
    .pop .X (fun _ o => EmitSS.isT o) <| .branch id onTrue onFalse

def pushOffset (s : Side) : ℕ → TM2.Stmt Γ Lab Bool → TM2.Stmt Γ Lab Bool
  | 0, q => q
  | n + 1, q => .push s.key (fun _ => s.unit) (pushOffset s n q)

/-- The finite printing program. Its valid physical graph-word execution and exact canonical
output are proved in `HaplotypeCompassGraphEmitterValidRuns`. The globally bounded SAT
composition and its real host cleanup are proved in `HaplotypeCompassGraphSatTime` and
`HaplotypeCompassGraphEmitterHost`; no arbitrary-graph polynomial-time claim is needed there.
Numbers in the input are unary. All counters live on stacks, never in control labels. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .readN => readBit (go .done)
      (.push .N (fun _ => true) <| .push .Nr (fun _ => true) <|
       .push .W (fun _ => true) <| .push .W (fun _ => true) <| .push .W (fun _ => true) <|
       .push .Kb (fun _ => true) <| .push .Kb (fun _ => true) <|
       .push .Kb (fun _ => true) <| .push .Kb (fun _ => true) <| go .readN)
      (.push .W (fun _ => true) (go .vertexLoop))
  | .vertexLoop => decr .Nr (.edgeRead true) (.prepare (.vertex 0) .left .copy)
  | .prepare p s .copy =>
      xfer (p.endpoint s).origin.key [⟨s.key, s.unit⟩, ⟨.T, true⟩]
        (.prepare p s .copy) (.prepare p s .restore)
  | .prepare p s .restore =>
      xfer .T [⟨(p.endpoint s).origin.key, (p.endpoint s).origin.unit⟩]
        (.prepare p s .restore) (.prepare p s .offset)
  | .prepare p .left .offset => pushOffset .left (p.endpoint .left).offset.val
      (go (.prepare p .right .copy))
  | .prepare p .right .offset => pushOffset .right (p.endpoint .right).offset.val
      (go (.row p .copyL))
  | .row p l => mapS rowEmbedding (rowLabel p) (EmitRow.prog p.same l)
  | .clear p .left => decr .L (.clear p .right) (.clear p .left)
  | .clear p .right => decr .R (afterPattern p) (.clear p .right)
  | .vertexNext => .push .Vb (fun _ => true) <| .push .Vb (fun _ => true) <|
      .push .Vb (fun _ => true) <| go .vertexLoop
  | .edgeRead first => readBit (go (if first then .finishBudget else .done))
      (.push .U (fun _ => true) <| .push .Ub (fun _ => true) <|
       .push .Ub (fun _ => true) <| .push .Ub (fun _ => true) <| go (.edgeRead false))
      (go .secondRead)
  | .secondRead => readBit (go .done)
      (.push .V (fun _ => true) <| .push .Vbe (fun _ => true) <|
       .push .Vbe (fun _ => true) <| .push .Vbe (fun _ => true) <| go .secondRead)
      (go (.compare .firstBound))
  | .compare c => cmpStep c.firstKey c.secondKey .Hc .Sc true true (.compare c)
      (.restore c .lt .first) (.restore c .eq .first) (.restore c .gt .first)
  | .restore c o .first => xfer .Hc [⟨c.firstKey, c.firstUnit⟩]
      (.restore c o .first) (.restore c o .second)
  | .restore c o .second => xfer .Sc [⟨c.secondKey, c.secondUnit⟩]
      (.restore c o .second) (afterComparison c o)
  | .addBudget => .push .Kb (fun _ => true) <| .push .Kb (fun _ => true) <|
      .push .Kb (fun _ => true) <| go (.prepare (.edge 0) .left .copy)
  | .clearEdge i => decr (edgeKey i)
      (if hi : i.val + 1 < 4 then .clearEdge ⟨i.val + 1, hi⟩ else .edgeRead true)
      (.clearEdge i)
  | .finishBudget => xfer .Kb [⟨.un .A, EmitSS.U⟩] .finishBudget (.budget (.emit .hv))
  | .budget l => mapS unaryEmbedding (unaryLabel Lab.budget .finishSeparator)
      (UnaryNat.prog false l)
  | .finishSeparator => .push .O (fun _ => false) (go .finishRows)
  | .finishRows => moveB .Z .O some id .finishRows .finishWidth
  | .finishWidth => xfer .W [⟨.un .A, EmitSS.U⟩] .finishWidth (.width (.emit .hv))
  | .width l => mapS unaryEmbedding (unaryLabel Lab.width .done) (UnaryNat.prog true l)
  | .done => .halt

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
