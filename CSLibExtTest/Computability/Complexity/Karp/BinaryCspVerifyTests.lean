/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
public import CSLibExt.Computability.Complexity.Karp.BinaryCsp
public meta import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
public meta import CSLibExt.Computability.Complexity.Karp.BinaryCsp

/-! Tests for the BINARY CONSTRAINT SATISFACTION verifier machine and its check. -/

namespace Cslib.Complexity.Karp.CspVerify.Tests

open Turing MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label and the number of steps taken. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ × ℕ
  | 0, t, c => (c, t)
  | n + 1, t, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M n (t + 1) c' else (c, t)
    | none => (c, t)

/-- The initial stacks: `x` on `X`, `w` on `W`, every other stack empty. -/
private def init (x w : List Bool) : ∀ _ : K, List Bool
  | .X => x
  | .W => w
  | _ => []

/-- Run `prog` on `(x, w)` from `start`. -/
private def go (x w : List Bool) : TM2.Cfg (fun _ : K => Bool) Lab Bool × ℕ :=
  runF prog 400000 0 ⟨some start, false, init x w⟩

/-- The number of steps of the run on `(x, w)`. -/
private def steps (x w : List Bool) : ℕ := (go x w).2

/-- The run halts at the label `cspCheck` predicts, within the bound of `run`. -/
private def ok (x w : List Bool) : Bool :=
  let (c, t) := go x w
  c.l == some (if cspCheck x w then .yes else .no) &&
    t ≤ 1024 * (x.length + w.length + 1) ^ 3

/-- Encode an instance. -/
private def enc (i : BinaryCspInstance) : List Bool := bitEncode i

/-- Encode a certificate. -/
private def cert (a : List ℕ) : List Bool := bitEncode a

/-- Both the check and the machine give `b` on `(x, w)`. -/
private def agrees (x w : List Bool) (b : Bool) : Bool := cspCheck x w == b && ok x w

/-! ### The triangle, through the reduction -/

/-- The image of the triangle `0 - 1 - 2` under the reduction from 3-COLOR. -/
private def t1 : List Bool := reduceCsp (encodeE 3 [(0, 1), (1, 2), (2, 0)])

#guard t1.length == 478
#guard cert [0, 1, 2] == [false, true, true, false, true, false, true, true, false]
#guard agrees t1 (cert [0, 1, 2]) true
#guard agrees t1 (cert [2, 0, 1]) true
#guard agrees t1 (cert [0, 1, 1]) false
#guard agrees t1 (cert [0, 1, 3]) false
#guard agrees t1 (cert [0, 1]) false
#guard agrees t1 (cert [0, 1, 2, 0]) false
#guard agrees t1 (cert [0, 1, 2] ++ [true]) false
#guard agrees t1 (cert [0, 1, 2] ++ [false]) false

/-! ### Range trap, empty instances, lenient values -/

/-- Feasible through the `getD` default, but not well formed. -/
private def r1 : BinaryCspInstance := ([[0], [0]], [(0, 2, [(0, 0)])])

#guard (enc r1).length == 32
#guard agrees (enc r1) (cert [0, 0]) false

example : ¬ WellFormed r1 ∧ BinaryCspFeasible r1 :=
  ⟨by unfold WellFormed r1; decide, ⟨[0, 0], by unfold r1; decide⟩⟩

#guard enc ([], []) == [false]
#guard agrees [false] [] true
#guard agrees [false] (cert [0]) false

#guard enc ([[]], []) == [true, false, false]

/-- All bit strings of length at most `n`. -/
private def upTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => [] :: ((upTo n).flatMap fun l => [false :: l, true :: l])

#guard (upTo 8).all fun w => agrees [true, false, false] w false

/-- The domain list `[[2]]`, with `2` written leniently as the payload `0`. -/
private def l1 : List Bool := delimit (delimit (delimit [false]))

#guard l1.length == 15
#guard agrees l1 (cert [2]) true
#guard agrees l1 (delimit [false]) true
#guard agrees l1 (cert [0]) false

/-! ### Relation scanning, bit order, loops -/

#guard agrees (enc ([[3], [4]], [(0, 1, [(1, 2), (3, 4)])])) (cert [3, 4]) true
#guard agrees (enc ([[3], [4]], [(0, 1, [(1, 2)])])) (cert [3, 4]) false
#guard agrees (enc ([[6, 3], [5]], [(0, 1, [(3, 5)])])) (cert [3, 5]) true
#guard agrees (enc ([[6, 3], [5]], [(0, 1, [(3, 5)])])) (cert [6, 5]) false
#guard agrees (enc ([[0, 1]], [(0, 0, [(1, 1)])])) (cert [1]) true
#guard agrees (enc ([[0, 1]], [(0, 0, [(1, 1)])])) (cert [0]) false
#guard agrees (enc ([[0]], [(0, 0, [])])) (cert [0]) false

/-- A relation whose matching pair is followed by a broken frame. The domain
field holds the single domain `[0]`, so the certificate passes the domain
phase and the rejection happens in the relation scan. -/
private def m1 : List Bool :=
  delimit (bitEncode ([[0]] : List (List ℕ))) ++
    delimit (delimit [] ++ delimit [] ++ (bitEncode ([(0, 0)] : List (ℕ × ℕ)) ++ delimit [true]))

#guard agrees (enc ([[0]], [(0, 0, [(0, 0)])])) (cert [0]) true
#guard agrees m1 (cert [0]) false

/-- A first index written leniently as the payload `0`, which reads as `2`. -/
private def n1 : List Bool :=
  delimit (bitEncode ([[5], [6], [7]] : List (List ℕ))) ++
    delimit (delimit [false] ++ delimit [] ++ bitEncode ([(7, 5)] : List (ℕ × ℕ)))

#guard agrees n1 (cert [5, 6, 7]) true

/-- The accepting pair `(2, 5)` with the first value written leniently as
the payload `0`. -/
private def q1 : List Bool :=
  delimit (bitEncode ([[2], [5]] : List (List ℕ))) ++
    delimit (delimit [] ++ delimit [true] ++
      delimit (delimit [false] ++ Computability.encodeNat 5))

/-- The same accepting pair `(2, 5)` with the second value written leniently
as the payload `10`. -/
private def q2 : List Bool :=
  delimit (bitEncode ([[2], [5]] : List (List ℕ))) ++
    delimit (delimit [] ++ delimit [true] ++
      delimit (delimit (Computability.encodeNat 2) ++ [true, false]))

#guard agrees q1 (cert [2, 5]) true
#guard agrees q2 (cert [2, 5]) true

/-! ### The exported frame-checking functions -/

#guard memRaw 0 [] == some false
#guard memRaw 0 [true] == none
#guard memRaw 2 (bitEncode ([1, 2] : List ℕ)) == some true
#guard pairsRaw 0 0 [] == some false
#guard pairsRaw 0 0 [true] == none
#guard pairsRaw 2 5 (bitEncode ([(2, 5)] : List (ℕ × ℕ))) == some true
#guard domCheck (bitEncode ([[0, 2], [3]] : List (List ℕ))) (cert [2, 3]) == some [2, 3]
#guard domCheck (bitEncode ([[0, 2], [3]] : List (List ℕ))) (cert [1, 3]) == none
#guard oneCon [5, 6] (bitEncode ((0, 1, [(5, 6)]) : ℕ × ℕ × List (ℕ × ℕ))) == true
#guard oneCon [5, 6] (bitEncode ((0, 2, [(5, 6)]) : ℕ × ℕ × List (ℕ × ℕ))) == false
#guard conCheck [5, 6]
    (bitEncode ([(0, 1, [(5, 6)]), (1, 0, [(6, 5)])] : List (ℕ × ℕ × List (ℕ × ℕ)))) == true
#guard conCheck [5, 6]
    (bitEncode ([(0, 1, [(5, 6)]), (1, 0, [(5, 6)])] : List (ℕ × ℕ × List (ℕ × ℕ)))) == false
#guard decBits (Computability.encodeNat 8) == Computability.encodeNat 7

/-! ### Huge index, big values, malformed input -/

/-- An index of `2 ^ 40`, far past the table. -/
private def h1 : List Bool := enc ([[0], [0]], [(2 ^ 40, 0, [(0, 0)])])

#guard h1.length == 188
#guard agrees h1 (cert [0, 0]) false
#guard steps h1 (cert [0, 0]) ≤ 2000

#guard agrees (enc ([[10 ^ 6], [2 ^ 20 + 1]], [(0, 1, [(10 ^ 6, 2 ^ 20 + 1)])]))
  (cert [10 ^ 6, 2 ^ 20 + 1]) true

#guard [[], [true], [false, true], t1 ++ [true], t1 ++ [false], t1.dropLast].all fun x =>
  agrees x (cert [0, 1, 2]) false

/-! ### Sweeps -/

-- S1: every short input against every short certificate.
#guard (upTo 9).all fun x => (upTo 4).all fun w => ok x w

/-- Domains for the structured sweep. -/
private def doms : List (List ℕ) := [[], [0], [1, 2], [0, 1]]

/-- Relations for the structured sweep. -/
private def rels : List (List (ℕ × ℕ)) := [[], [(0, 1)], [(1, 0), (1, 1)]]

/-- Lists of length at most `n` over `xs`. -/
private def listsUpTo {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: ((listsUpTo xs n).flatMap fun l => xs.map (· :: l))

/-- Lists of length exactly `n` over `xs`. -/
private def listsOf {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (listsOf xs n).flatMap fun l => xs.map (· :: l)

/-- Constraints for the structured sweep: indices below `3`. -/
private def cons1 : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  (List.range 3).flatMap fun j => (List.range 3).flatMap fun k => rels.map fun P => (j, k, P)

-- S2: instances with at most two variables and at most one constraint; every certificate
-- over `{0, 1, 2}` of the right length, plus one short and one long.
#guard (listsUpTo doms 2).all fun ds => (listsUpTo cons1 1).all fun cs =>
  let x := enc (ds, cs)
  ((listsOf [0, 1, 2] ds.length) ++ [ds.drop 1 |>.map fun _ => 0, 0 :: ds.map fun _ => 0]).all
    fun a => ok x (cert a)

/-- A coloring of three vertices is proper on an edge list. -/
private def proper (c : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all fun e => e.1 == e.2 || c.getD e.1 0 != c.getD e.2 0

-- S3: the reduction link, on every edge list over three vertices with at most three edges.
#guard (listsUpTo ((List.range 3).flatMap fun u => (List.range 3).map fun v => (u, v)) 3).all
  fun es => (listsOf [0, 1, 2] 3).all fun c =>
    cspCheck (reduceCsp (encodeE 3 es)) (cert c) == proper c es

/-! ### Halting labels and axioms -/

example : prog .yes = .halt := rfl
example : prog .no = .halt := rfl

#print axioms Cslib.Complexity.Karp.CspVerify.run
#print axioms Cslib.Complexity.Karp.isPolyTime_cspCheck
#print axioms MetaMathlibExt.Complexity.NPComplete.BinaryCsp.binaryCsp_mem_NP

end Cslib.Complexity.Karp.CspVerify.Tests
