/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinaryCspCorrect
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

/-!
# Karp reductions, component: 3-COLOR → BINARY CONSTRAINT SATISFACTION

One `TM2` machine `prog` computing `reduceCsp` of `Cslib.Complexity.Karp` on raw bits, in time
linear in the input (`run` states the bound as `1000 · (|x| + 1)`).

The input `x` lies on stack `X` as `Sym.bit`s; the output is built on the `Bool` stack `O`, which
reads top first. The canonical encoding of `cspOfGraph n es` is `n` copies of the 38-bit domain
block `colBlk`, then `false`, then one self-delimiting frame per edge
(`bitEncode_cspOfGraph`). The phases:

1. Parse `n` in unary onto the counter `N`. If `X` ends inside it, write `bitEncode noCsp`
   (label `bad`).
2. For each edge, read `u` and `v` in unary onto the counters `U` and `V` (an edge cut off by the
   end of `X` goes to `bad`) and compare them (`cmpStep`, scratch `Hc` and `Sc`). Then build the
   canonical encoding of the constraint `(u, v, cspEdgeRel u v)` on the copy `un O` of the
   conversion's output stack: the relation bits `relBits (decide (u = v))`, then `v` and then `u`
   as framed binary numbers, each written by the embedded copy of
   `PolynomialEncoding.UnaryNat.prog true` running on the stacks `un k`. Finally `emitFrame`
   moves the constraint's self-delimiting frame, reversed, onto the accumulator `Z`.
3. When `X` is empty, move `Z` onto `O` (which restores the edge order), push the terminator
   `false` of the domain list, and prepend one `colBlk` per unit of `N`.

`O` is untouched until phase 3 or `bad`, so undecodable input leaves exactly `bitEncode noCsp` on
it; the host empties the other stacks.

`run`: from `start` with `x` on `X` and the other stacks empty, `prog` reaches `done` with
`reduceCsp x` on `O`. The host component `emitCspComp` gives `isPolyTime_reduceCsp`, and with
`col3Dec_eq_binaryCspDec_reduceCsp` the reduction `col3Dec_polyManyOneRed_binaryCspDec`.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.EmitCsp

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
  MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.BinaryCsp
  Cslib.CookLevin Cslib.Complexity.SatVerifier Cslib.Complexity.PolynomialEncoding

/-! ### Output layout -/

/-- **Domain block of one variable.** The list obtained from the self-delimiting frame of the
canonical encoding of the palette $[0, 1, 2]$ by replacing each bit $c$ with the two bits
$\mathrm{true}, c$. It has $38$ bits; the self-delimiting frame of the canonical
encoding of the domain list of the binary CSP of a graph on $n$ vertices is $n$ copies
of it followed by $\mathrm{false}$, so the canonical encoding of the instance begins
that way (`bitEncode_cspOfGraph`). -/
def colBlk : List Bool := (delimit (bitEncode cspColors)).flatMap fun b => [true, b]

/-- **Relation bits of an edge constraint.** For a bit $e$, the canonical encoding of the list of
pairs of equal colors if $e$ is true, and of the list of pairs of distinct colors if $e$ is
false. -/
def relBits (e : Bool) : List Bool := bitEncode (if e then cspEq else cspNe)

/-- **Relation bits of an edge.** For natural numbers $u$ and $v$, the relation bits of the truth
value of $u = v$ are the canonical encoding of the relation of the edge constraint of $u$ and
$v$. -/
theorem relBits_decide (u v : ℕ) : relBits (decide (u = v)) = bitEncode (cspEdgeRel u v) := by
  by_cases h : u = v <;> simp [relBits, cspEdgeRel, h]

/-- **Encoding of a constraint.** For natural numbers $u$ and $v$ and a list $R$ of pairs of
natural numbers, the canonical encoding of the constraint $(u, v, R)$ is the self-delimiting frame
of the binary representation of $u$, then the self-delimiting frame of the binary representation
of $v$, then the canonical encoding of $R$. -/
theorem bitEncode_edge (u v : ℕ) (R : List (ℕ × ℕ)) :
    bitEncode (u, v, R) = delimit (Computability.encodeNat u) ++
      (delimit (Computability.encodeNat v) ++ bitEncode R) := by
  have h1 : bitEncode (u, v, R) = delimit (bitEncode u) ++ bitEncode (v, R) := rfl
  have h2 : bitEncode (v, R) = delimit (bitEncode v) ++ bitEncode R := rfl
  rw [h1, h2, BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]

/-- Encoding of the domain list, unfolded. -/
private theorem ce_a_bitEncode_doms (n : ℕ) :
    bitEncode (List.replicate n cspColors) = rep (delimit (bitEncode cspColors)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrep : List.replicate (n + 1) cspColors
        = cspColors :: List.replicate n cspColors := by rw [List.replicate_succ]
    have hcons : ∀ m : ℕ, bitEncode (cspColors :: List.replicate m cspColors)
        = delimit (bitEncode cspColors) ++ bitEncode (List.replicate m cspColors) :=
      fun m => rfl
    rw [hrep, hcons, ih, rep_succ]

/-- The self-delimiting frame, unfolded. -/
private theorem ce_a_delimit_eq (l : List Bool) :
    delimit l = l.flatMap (fun b => [true, b]) ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hdel : delimit (b :: l) = true :: b :: delimit l := rfl
    have hflat : (b :: l).flatMap (fun b => [true, b])
        = [true, b] ++ l.flatMap (fun b => [true, b]) := rfl
    rw [hdel, ih, hflat]
    simp

/-- Repeated domain blocks as a flat map. -/
private theorem ce_a_flatMap_rep_colBlk (n : ℕ) :
    (rep (delimit (bitEncode cspColors)) n).flatMap (fun b => [true, b])
      = rep colBlk n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rep_succ, ih, List.flatMap_append, colBlk]

/-- The framed domain list encoding. -/
private theorem ce_a_delimit_doms (n : ℕ) :
    delimit (bitEncode (List.replicate n cspColors)) = rep colBlk n ++ [false] := by
  rw [ce_a_bitEncode_doms, ce_a_delimit_eq, ce_a_flatMap_rep_colBlk]

/-- Encoding of a nonempty list of constraints. -/
private theorem ce_a_bitEncode_cons (es : List (ℕ × ℕ)) :
    bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
      = es.flatMap fun e => delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hstep : bitEncode ((e :: es).map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
        = delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) ++
          bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)) := rfl
    have hflat :
        (e :: es).flatMap (fun e => delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)))
          = delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) ++
            (es.flatMap fun e => delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))) := rfl
    rw [hstep, hflat, ih]

/-- **Encoding of the binary CSP of a graph.** For a natural number $n$ and a list $es$ of pairs
of natural numbers, the canonical encoding of the binary CSP of $n$ and $es$ is $n$ copies of the
domain block, then $\mathrm{false}$, then, for each pair $(u, v)$ of $es$ in order, the
self-delimiting frame of the canonical encoding of the constraint $(u, v, R)$, where $R$ is the
relation of the edge constraint of $u$ and $v$. -/
theorem bitEncode_cspOfGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (cspOfGraph n es) = rep colBlk n ++ false ::
      es.flatMap fun e => delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2)) := by
  have hpair : bitEncode (cspOfGraph n es)
      = delimit (bitEncode (List.replicate n cspColors)) ++
        bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)) := rfl
  rw [hpair, ce_a_delimit_doms, ce_a_bitEncode_cons]
  simp [List.append_assoc]

/-- **Encoding of the infeasible instance.** The canonical encoding of the binary CSP instance
with one variable of empty domain and no constraints is
$(\mathrm{true}, \mathrm{false}, \mathrm{false})$. -/
theorem bitEncode_noCsp : bitEncode noCsp = [true, false, false] := by
  rfl

/-! ### The machine -/

/-- **Stacks of the BINARY CSP emitter.** The machine has eight stacks of its own and a copy of
each of the fifteen stacks of the SUBSET-SUM emitter: the input $X$ and the output $O$; $N$, which
holds the number $n$ of vertices; $U$ and $V$, which hold the endpoints of the current edge; the
scratch stacks $H_c$ and $S_c$ of their comparison; $Z$, which accumulates the frames of the
finished constraints in reverse; and, for each stack $k$ of the SUBSET-SUM emitter, the copy
$\mathrm{un}(k)$, on which the embedded unary-to-binary conversion runs. -/
inductive K | X | O | N | U | V | Hc | Sc | Z | un (k : EmitSS.K)
  deriving DecidableEq

/-- **The stacks of the BINARY CSP emitter, listed.** The eight stacks of the machine and the
fifteen copies of the stacks of the SUBSET-SUM emitter. -/
instance K.instFintype : Fintype K where
  elems := ⟨↑[K.X, .O, .N, .U, .V, .Hc, .Sc, .Z, .un .X, .un .O, .un .A, .un .H, .un .N,
    .un .M, .un .C, .un .S1, .un .S2, .un .Y, .un .Z, .un .T, .un .L, .un .R, .un .Rt],
    by decide⟩
  complete := fun x => by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | k <;> try decide
    cases k <;> decide

/-- **Stack alphabets of the BINARY CSP emitter.** The output stack $O$ and the accumulator $Z$
hold booleans, the copy $\mathrm{un}(k)$ of a stack $k$ of the SUBSET-SUM emitter has the alphabet
of $k$, and every other stack holds token symbols. -/
@[reducible] def Γ : K → Type
  | .O | .Z => Bool
  | .un k => EmitSS.Γ k
  | _ => Sym

/-- **Labels of the BINARY CSP emitter.** The control labels are: $\mathrm{rdN}$ (reading the
number of vertices); $\mathrm{ed}$ (the start of an edge, or the end of the input); $\mathrm{rdU}$
and $\mathrm{rdV}$ (reading the endpoints of an edge); $\mathrm{cmp}$ and, for every ordering
$o$, the labels $\mathrm{rc}(o)$ and $\mathrm{rcB}(o)$ (comparing the endpoints); $\mathrm{rel}(e)$
for each bit $e$ (writing the relation bits); $\mathrm{mvV}$, $\mathrm{mvU}$ and, for every label
$l$ of the unary-to-binary conversion, its copies $\mathrm{binV}(l)$ and $\mathrm{binU}(l)$
(writing the endpoints in binary); $\mathrm{frm}$ (moving the frame of a constraint onto the
accumulator); $\mathrm{fin}$, $\mathrm{fz}$ and $\mathrm{fD}$ (writing the output);
$\mathrm{bad}$, which writes the encoding of the infeasible instance; and the halting label
$\mathrm{done}$. -/
inductive Lab
  | rdN | ed | rdU | rdV | cmp | rc (o : Ordering) | rcB (o : Ordering) | rel (e : Bool)
  | mvV | binV (l : UnaryNat.Lab) | mvU | binU (l : UnaryNat.Lab) | frm
  | fin | fz | fD | bad | done
  deriving DecidableEq

/-- **Enumeration of the labels of the BINARY CSP emitter.** The labels correspond to the sum of
$\mathrm{Fin}\,21$, numbering the twenty-one labels outside the two conversions, and two copies of
the labels of the unary-to-binary conversion. -/
def labEquiv : Lab ≃ Fin 21 ⊕ UnaryNat.Lab ⊕ UnaryNat.Lab where
  toFun
    | .rdN => .inl 0
    | .ed => .inl 1
    | .rdU => .inl 2
    | .rdV => .inl 3
    | .cmp => .inl 4
    | .rc .lt => .inl 5
    | .rc .eq => .inl 6
    | .rc .gt => .inl 7
    | .rcB .lt => .inl 8
    | .rcB .eq => .inl 9
    | .rcB .gt => .inl 10
    | .rel false => .inl 11
    | .rel true => .inl 12
    | .mvV => .inl 13
    | .mvU => .inl 14
    | .frm => .inl 15
    | .fin => .inl 16
    | .fz => .inl 17
    | .fD => .inl 18
    | .bad => .inl 19
    | .done => .inl 20
    | .binV l => .inr (.inl l)
    | .binU l => .inr (.inr l)
  invFun
    | .inl i => match i.val with
      | 0 => .rdN
      | 1 => .ed
      | 2 => .rdU
      | 3 => .rdV
      | 4 => .cmp
      | 5 => .rc .lt
      | 6 => .rc .eq
      | 7 => .rc .gt
      | 8 => .rcB .lt
      | 9 => .rcB .eq
      | 10 => .rcB .gt
      | 11 => .rel false
      | 12 => .rel true
      | 13 => .mvV
      | 14 => .mvU
      | 15 => .frm
      | 16 => .fin
      | 17 => .fz
      | 18 => .fD
      | 19 => .bad
      | _ => .done
    | .inr (.inl l) => .binV l
    | .inr (.inr l) => .binU l
  left_inv l := by
    rcases l with _ | _ | _ | _ | _ | o | o | e | _ | l | _ | l | _ | _ | _ | _ | _ | _
    all_goals first | rfl | (cases o <;> rfl) | (cases e <;> rfl)
  right_inv l := by
    rcases l with i | l | l
    · revert i
      decide
    · rfl
    · rfl

/-- **The labels of the BINARY CSP emitter, enumerated.** Through the label enumeration. -/
instance Lab.instFintype : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

/-- **Embedding of the unary-to-binary conversion.** The stack embedding that sends each stack $k$
of the SUBSET-SUM emitter to its copy $\mathrm{un}(k)$ in the BINARY CSP emitter, with the same
alphabet. -/
def unEmb : SEmb EmitSS.Γ Γ := ⟨K.un, fun _ _ h => K.un.inj h, fun _ => Equiv.refl _⟩

/-- **Labels of the conversion of the second endpoint.** The label map that sends the halting
label of the unary-to-binary conversion to $\mathrm{mvU}$ and every other label $l$ of the
conversion to its copy $\mathrm{binV}(l)$. -/
def binVLabel : UnaryNat.Lab → Lab
  | .done => .mvU
  | l => .binV l

/-- **Labels of the conversion of the first endpoint.** The label map that sends the halting
label of the unary-to-binary conversion to $\mathrm{frm}$ and every other label $l$ of the
conversion to its copy $\mathrm{binU}(l)$. -/
def binULabel : UnaryNat.Lab → Lab
  | .done => .frm
  | l => .binU l

/-- **Clean scratch stacks.** Stack contents of the BINARY CSP emitter are clean when the endpoint
counters $U$ and $V$, the comparison scratch stacks $H_c$ and $S_c$, and every copy
$\mathrm{un}(k)$ of a stack of the SUBSET-SUM emitter are empty. -/
def Clean (S : ∀ k, List (Γ k)) : Prop :=
  S .U = [] ∧ S .V = [] ∧ S .Hc = [] ∧ S .Sc = [] ∧ ∀ k, S (.un k) = []

/-- **The BINARY CSP emitter machine.** A multi-stack machine with the labels of the BINARY CSP
emitter as control labels, a Boolean internal state, and the stacks of the emitter. Stacks are
read top first, the counter unit is the counter unit of the SUBSET-SUM emitter, and to prepend a
list to a stack is to push it so that it reads top first. The labels act as follows.

$\mathrm{rdN}$: if $X$ is empty, go to $\mathrm{bad}$; otherwise pop $X$, and if the popped
symbol is $\mathrm{bit}(\mathrm{true})$ push a unit on $N$ and repeat, else go to $\mathrm{ed}$.
$\mathrm{ed}$: go to $\mathrm{fin}$ if $X$ is empty, else to $\mathrm{rdU}$. $\mathrm{rdU}$ and
$\mathrm{rdV}$: as $\mathrm{rdN}$, pushing units on $U$ and on $V$ and continuing at
$\mathrm{rdV}$ and at $\mathrm{cmp}$ respectively.

$\mathrm{cmp}$: pop $U$ and $V$ together, pushing a unit on $H_c$ for each symbol popped from $U$
and on $S_c$ for each symbol popped from $V$, until one of them was empty; go to $\mathrm{rc}(o)$
where $o$ is $<$, $=$ or $>$ according as only $U$, both, or only $V$ was empty.
$\mathrm{rc}(o)$ pops $H_c$ until it is empty, pushing a unit on $U$ for each popped symbol, then
$\mathrm{rcB}(o)$ pops $S_c$ until it is empty, pushing a unit on $V$ for each, and goes to
$\mathrm{rel}(e)$, where $e$ is true exactly when $o$ is $=$. $\mathrm{rel}(e)$: prepend the
relation bits of $e$ to $\mathrm{un}(O)$ and go to $\mathrm{mvV}$.

$\mathrm{mvV}$ pops $V$ until it is empty, pushing a unit on $\mathrm{un}(A)$ for each, and goes
to $\mathrm{binV}(\mathrm{emit}(\mathrm{hv}))$. At $\mathrm{binV}(l)$ the machine runs the
statement at $l$ of the unary-to-binary conversion with framed output on the copies
$\mathrm{un}(k)$, continuing at $\mathrm{mvU}$ where the conversion halts. $\mathrm{mvU}$ and
$\mathrm{binU}(l)$: the same for $U$, continuing at $\mathrm{frm}$. $\mathrm{frm}$: while
$\mathrm{un}(O)$ is nonempty, pop its top bit $c$ and push $\mathrm{true}$ and then $c$ on $Z$;
then push $\mathrm{false}$ on $Z$ and go to $\mathrm{ed}$.

$\mathrm{fin}$: while $Z$ is nonempty, pop its top bit and push it on $O$; then go to
$\mathrm{fz}$. $\mathrm{fz}$: push $\mathrm{false}$ on $O$ and go to $\mathrm{fD}$.
$\mathrm{fD}$ pops $N$ until it is empty, prepending the domain block to $O$ for each popped
symbol, and goes to $\mathrm{done}$. $\mathrm{bad}$: prepend
$(\mathrm{true}, \mathrm{false}, \mathrm{false})$ to $O$ and go to $\mathrm{done}$.
$\mathrm{done}$: halt. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .rdN => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .bad) <|
      .pop .X (fun _ o => EmitSS.isT o) <| .branch id
        (.push .N (fun _ => EmitSS.U) (.goto fun _ => .rdN)) (.goto fun _ => .ed)
  | .ed => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .fin)
      (.goto fun _ => .rdU)
  | .rdU => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .bad) <|
      .pop .X (fun _ o => EmitSS.isT o) <| .branch id
        (.push .U (fun _ => EmitSS.U) (.goto fun _ => .rdU)) (.goto fun _ => .rdV)
  | .rdV => .peek .X (fun _ o => o.isNone) <| .branch id (.goto fun _ => .bad) <|
      .pop .X (fun _ o => EmitSS.isT o) <| .branch id
        (.push .V (fun _ => EmitSS.U) (.goto fun _ => .rdV)) (.goto fun _ => .cmp)
  | .cmp => cmpStep .U .V .Hc .Sc EmitSS.U EmitSS.U .cmp (.rc .lt) (.rc .eq) (.rc .gt)
  | .rc o => xfer .Hc [⟨.U, EmitSS.U⟩] (.rc o) (.rcB o)
  | .rcB o => xfer .Sc [⟨.V, EmitSS.U⟩] (.rcB o) (.rel (o == .eq))
  | .rel e => emitR (.un .O) (relBits e) .mvV
  | .mvV => xfer .V [⟨.un .A, EmitSS.U⟩] .mvV (.binV (.emit .hv))
  | .binV l => mapS unEmb binVLabel (UnaryNat.prog true l)
  | .mvU => xfer .U [⟨.un .A, EmitSS.U⟩] .mvU (.binU (.emit .hv))
  | .binU l => mapS unEmb binULabel (UnaryNat.prog true l)
  | .frm => emitFrame (.un .O) .Z some id .frm .ed
  | .fin => moveB .Z .O some id .fin .fz
  | .fz => emit .O [false] .fD
  | .fD => xferE .N .O colBlk .fD .done
  | .bad => emitR .O [true, false, false] .done
  | .done => .halt

/-- **Start label of the BINARY CSP emitter.** The machine starts at the label $\mathrm{rdN}$,
which reads the number of vertices. -/
def start : Lab := .rdN

/-- **The conversion of the second endpoint is embedded.** The unary-to-binary conversion with
framed output embeds in the BINARY CSP emitter along the stack embedding into the copies
$\mathrm{un}(k)$ and the labels of the conversion of the second endpoint. -/
theorem embeds_binV : Embeds unEmb binVLabel (UnaryNat.prog true) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- **The conversion of the first endpoint is embedded.** The unary-to-binary conversion with
framed output embeds in the BINARY CSP emitter along the stack embedding into the copies
$\mathrm{un}(k)$ and the labels of the conversion of the first endpoint. -/
theorem embeds_binU : Embeds unEmb binULabel (UnaryNat.prog true) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### Phases -/

/-- One step of the vertex-count loop on a true bit. -/
private theorem ce_b_rdN_true (v : Bool) (St : ∀ k, List (Γ k)) (t : List (Γ .X))
    (hX : St .X = Sym.bit true :: t) :
    TM2.stepAux (prog .rdN) v St =
      ⟨some .rdN, true, update (update St .X t) .N (EmitSS.U :: St .N)⟩ := by
  have hN : (update St .X t) .N = St .N :=
    Function.update_of_ne (show K.N ≠ K.X by decide) _ _
  simp only [prog, TM2.stepAux, hX, List.head?_cons, List.tail_cons,
    Option.isNone_some, EmitSS.isT_bit, Bool.cond_true, Bool.cond_false, id_eq, hN]

/-- The vertex-count loop ending on a false bit. -/
private theorem ce_b_rdN_false (v : Bool) (St : ∀ k, List (Γ k)) (t : List (Γ .X))
    (hX : St .X = Sym.bit false :: t) :
    TM2.stepAux (prog .rdN) v St = ⟨some .ed, false, update St .X t⟩ := by
  simp only [prog, TM2.stepAux, hX, List.head?_cons, List.tail_cons,
    Option.isNone_some, EmitSS.isT_bit, Bool.cond_false, id_eq]

/-- The vertex-count loop running off the input. -/
private theorem ce_b_rdN_nil (v : Bool) (St : ∀ k, List (Γ k)) (hX : St .X = []) :
    TM2.stepAux (prog .rdN) v St = ⟨some .bad, true, St⟩ := by
  simp only [prog, TM2.stepAux, hX, List.head?_nil, Option.isNone_none,
    Bool.cond_true, id_eq]

/-- **Reading the number of vertices.** Let $n$ and $i$ be natural numbers, $v$ a Boolean state,
$r = (r_1, \dots, r_m)$ a list of bits and $S$ stack contents such that stack $X$ holds, top
first, $n$ copies of $\mathrm{bit}(\mathrm{true})$, then $\mathrm{bit}(\mathrm{false})$, then
$\mathrm{bit}(r_1), \dots, \mathrm{bit}(r_m)$, and stack $N$ holds exactly $i$ copies of the
counter unit. Then $n + 1$ steps of the BINARY CSP emitter lead from label $\mathrm{rdN}$ with
state $v$ and stacks $S$ to label $\mathrm{ed}$ with some state and some stacks $S'$ such that
$S'(X)$ is $\mathrm{bit}(r_1), \dots, \mathrm{bit}(r_m)$, $S'(N)$ holds exactly $i + n$ copies of
the counter unit, and every stack other than $X$ and $N$ is unchanged. -/
theorem rdN_some (n : ℕ) : ∀ (i : ℕ) (v : Bool) (St : ∀ k, List (Γ k)) (r : List Bool),
    St .X = (List.replicate n true ++ false :: r).map Sym.bit → St .N = cnt EmitSS.U i →
    ∃ v' S', Run prog (n + 1) ⟨some .rdN, v, St⟩ ⟨some .ed, v', S'⟩ ∧ S' .X = r.map Sym.bit ∧
      S' .N = cnt EmitSS.U (i + n) ∧ ∀ j, j ≠ .X → j ≠ .N → S' j = St j := by
  induction n with
  | zero =>
    intro i v St r hX hN
    have hX0 : St .X = Sym.bit false :: r.map Sym.bit := by
      simp [hX, List.replicate_zero, List.nil_append, List.map_cons]
    have hstep := ce_b_rdN_false v St (r.map Sym.bit) hX0
    refine ⟨false, update St .X (r.map Sym.bit),
      Run.of_eq (Run.single hstep) (by omega), Function.update_self _ _ _, ?_, ?_⟩
    · rw [Function.update_of_ne (show K.N ≠ K.X by decide) _ _, hN, Nat.add_zero]
    · intro j hjX hjN
      exact Function.update_of_ne hjX _ _
  | succ n ih =>
    intro i v St r hX hN
    have hcons : (List.replicate (n + 1) true ++ false :: r).map Sym.bit =
        Sym.bit true :: (List.replicate n true ++ false :: r).map Sym.bit := by
      simp [List.replicate_succ, List.cons_append, List.map_cons]
    rw [hcons] at hX
    have hstep := ce_b_rdN_true v St _ hX
    set S1 :=
      update (update St .X ((List.replicate n true ++ false :: r).map Sym.bit)) .N
        (EmitSS.U :: St .N) with hS1
    have h1 : Run prog 1 ⟨some .rdN, v, St⟩ ⟨some .rdN, true, S1⟩ := Run.single hstep
    have hS1X : S1 .X = (List.replicate n true ++ false :: r).map Sym.bit := by
      rw [hS1, Function.update_of_ne (show K.X ≠ K.N by decide) _ _,
        Function.update_self _ _ _]
    have hS1N : S1 .N = cnt EmitSS.U (i + 1) := by
      rw [hS1, Function.update_self _ _ _, hN, cnt_succ]
    obtain ⟨v', S', h2, hS'X, hS'N, hframe⟩ := ih (i + 1) true S1 r hS1X hS1N
    have hadd : (i + 1) + n = i + (n + 1) := by omega
    rw [hadd] at hS'N
    have hcount : 1 + (n + 1) = (n + 1) + 1 := by omega
    refine ⟨v', S', Run.of_eq (Run.trans h1 h2) hcount, hS'X, hS'N, ?_⟩
    intro j hjX hjN
    rw [hframe j hjX hjN, hS1, Function.update_of_ne hjN _ _,
      Function.update_of_ne hjX _ _]

/-- **Unterminated vertex count.** Let $r = (r_1, \dots, r_m)$ be a list of bits on which reading
a unary length prefix fails. Then for every Boolean state $v$ and all stack contents $S$ whose
stack $X$ holds $\mathrm{bit}(r_1), \dots, \mathrm{bit}(r_m)$, top first, $m + 1$ steps of the
BINARY CSP emitter lead from label $\mathrm{rdN}$ with state $v$ and stacks $S$ to label
$\mathrm{bad}$ with some state and some stacks that agree with $S$ on every stack other than $X$
and $N$. -/
theorem rdN_none : ∀ (r : List Bool), readUnaryLength r = none →
    ∀ (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
    ∃ v' S', Run prog (r.length + 1) ⟨some .rdN, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ .N → S' j = St j := by
  intro r
  induction r with
  | nil =>
    intro h v St hX
    have hX0 : St .X = [] := by simp [hX, List.map_nil]
    have hstep := ce_b_rdN_nil v St hX0
    exact ⟨true, St, Run.of_eq (Run.single hstep) (by decide), fun j _ _ => rfl⟩
  | cons b rest ih =>
    cases b with
    | false =>
      intro h v St hX
      simp [readUnaryLength] at h
    | true =>
      intro h v St hX
      have hrest : readUnaryLength rest = none := by
        simp only [readUnaryLength] at h
        revert h
        cases hr : readUnaryLength rest with
        | none => intro _; rfl
        | some p => intro h; simp [Option.map_some] at h
      have hXc : St .X = Sym.bit true :: rest.map Sym.bit := by
        simp [hX, List.map_cons]
      have hstep := ce_b_rdN_true v St _ hXc
      set S1 := update (update St .X (rest.map Sym.bit)) .N (EmitSS.U :: St .N)
        with hS1
      have h1 : Run prog 1 ⟨some .rdN, v, St⟩ ⟨some .rdN, true, S1⟩ :=
        Run.single hstep
      have hS1X : S1 .X = rest.map Sym.bit := by
        rw [hS1, Function.update_of_ne (show K.X ≠ K.N by decide) _ _,
          Function.update_self _ _ _]
      obtain ⟨v', S', h2, hframe⟩ := ih hrest true S1 hS1X
      have hlen : (true :: rest).length = rest.length + 1 := rfl
      refine ⟨v', S', Run.of_eq (Run.trans h1 h2) (by omega), ?_⟩
      intro j hjX hjN
      rw [hframe j hjX hjN, hS1, Function.update_of_ne hjN _ _,
        Function.update_of_ne hjX _ _]

/-- Pushing a counter unit appends it to the stack. -/
private theorem ce_b_push_append {α : Type} (a : α) :
    ∀ (m : ℕ) (l : List α),
      cnt a m ++ (a :: l) = (a :: cnt a m) ++ l := by
  intro m
  induction m with
  | zero =>
      intro l
      simp [cnt, List.replicate_zero, List.nil_append, List.cons_append]
  | succ m ih =>
      intro l
      simp [cnt_succ, List.cons_append, ih]

/-- Reading the first endpoint in unary. -/
private theorem ce_b_rdU_some (u : ℕ) :
    ∀ (v : Bool) (St : ∀ k, List (Γ k)) (r : List Bool),
      St .X = (List.replicate u true ++ false :: r).map Sym.bit →
      ∃ v' S', Run prog (u + 1) ⟨some .rdU, v, St⟩ ⟨some .rdV, v', S'⟩ ∧
        S' .X = r.map Sym.bit ∧ S' .U = cnt EmitSS.U u ++ St .U ∧
        ∀ j, j ≠ .X → j ≠ .U → S' j = St j := by
  induction u with
  | zero =>
      intro v St r hX
      have hX0 : St .X = Sym.bit false :: r.map Sym.bit := by
        simp [hX, List.replicate_zero, List.nil_append, List.map_cons]
      have hstep :
          TM2.stepAux (prog .rdU) v St =
            ⟨some .rdV, false, update St .X (r.map Sym.bit)⟩ := by
        simp [prog, TM2.stepAux, hX0]
      refine ⟨false, update St .X (r.map Sym.bit), ?_, ?_, ?_, ?_⟩
      · simpa using Run.single hstep
      · simp [Function.update_self]
      · simp [Function.update_of_ne, List.nil_append]
      · intro j hjX _
        exact Function.update_of_ne hjX _ _
  | succ u ih =>
      intro v St r hX
      have hX1 :
          St .X =
            Sym.bit true :: (List.replicate u true ++ false :: r).map Sym.bit := by
        simp [hX, List.replicate_succ, List.cons_append, List.map_cons]
      have hstep :
          TM2.stepAux (prog .rdU) v St =
            ⟨some .rdU, true,
              update (update St .X ((List.replicate u true ++ false :: r).map Sym.bit)) .U
                (EmitSS.U :: St .U)⟩ := by
        simp [prog, TM2.stepAux, hX1, Function.update_of_ne]
      have hX1' :
          (update (update St .X ((List.replicate u true ++ false :: r).map Sym.bit)) .U
            (EmitSS.U :: St .U)) .X =
            (List.replicate u true ++ false :: r).map Sym.bit := by
        simp [Function.update_self, Function.update_of_ne]
      have hS1U :
          (update (update St .X ((List.replicate u true ++ false :: r).map Sym.bit)) .U
            (EmitSS.U :: St .U)) .U =
            EmitSS.U :: St .U := by
        simp [Function.update_self]
      have h1 :
          TM2.step prog ⟨some .rdU, v, St⟩ =
            some ⟨some .rdU, true,
              update (update St .X ((List.replicate u true ++ false :: r).map Sym.bit)) .U
                (EmitSS.U :: St .U)⟩ := by
        simp [TM2.step, hstep]
      obtain ⟨v', S', hrun, hX', hU', hfr⟩ := ih true _ _ hX1'
      have hUf : S' .U = cnt EmitSS.U (u + 1) ++ St .U := by
        rw [hU', hS1U, ce_b_push_append, cnt_succ]
      have hframe : ∀ j, j ≠ .X → j ≠ .U → S' j = St j := by
        intro j hjX hjU
        rw [hfr j hjX hjU]
        exact (Function.update_of_ne hjU _ _).trans (Function.update_of_ne hjX _ _)
      exact ⟨v', S', Run.head h1 hrun, hX', hUf, hframe⟩

/-- Reading the second endpoint in unary. -/
private theorem ce_b_rdV_some (w : ℕ) :
    ∀ (v : Bool) (St : ∀ k, List (Γ k)) (r : List Bool),
      St .X = (List.replicate w true ++ false :: r).map Sym.bit →
      ∃ v' S', Run prog (w + 1) ⟨some .rdV, v, St⟩ ⟨some .cmp, v', S'⟩ ∧
        S' .X = r.map Sym.bit ∧ S' .V = cnt EmitSS.U w ++ St .V ∧
        ∀ j, j ≠ .X → j ≠ .V → S' j = St j := by
  induction w with
  | zero =>
      intro v St r hX
      have hX0 : St .X = Sym.bit false :: r.map Sym.bit := by
        simp [hX, List.replicate_zero, List.nil_append, List.map_cons]
      have hstep :
          TM2.stepAux (prog .rdV) v St =
            ⟨some .cmp, false, update St .X (r.map Sym.bit)⟩ := by
        simp [prog, TM2.stepAux, hX0]
      refine ⟨false, update St .X (r.map Sym.bit), ?_, ?_, ?_, ?_⟩
      · simpa using Run.single hstep
      · simp [Function.update_self]
      · simp [Function.update_of_ne, List.nil_append]
      · intro j hjX _
        exact Function.update_of_ne hjX _ _
  | succ w ih =>
      intro v St r hX
      have hX1 :
          St .X =
            Sym.bit true :: (List.replicate w true ++ false :: r).map Sym.bit := by
        simp [hX, List.replicate_succ, List.cons_append, List.map_cons]
      have hstep :
          TM2.stepAux (prog .rdV) v St =
            ⟨some .rdV, true,
              update (update St .X ((List.replicate w true ++ false :: r).map Sym.bit)) .V
                (EmitSS.U :: St .V)⟩ := by
        simp [prog, TM2.stepAux, hX1, Function.update_of_ne]
      have hX1' :
          (update (update St .X ((List.replicate w true ++ false :: r).map Sym.bit)) .V
            (EmitSS.U :: St .V)) .X =
            (List.replicate w true ++ false :: r).map Sym.bit := by
        simp [Function.update_self, Function.update_of_ne]
      have hS1V :
          (update (update St .X ((List.replicate w true ++ false :: r).map Sym.bit)) .V
            (EmitSS.U :: St .V)) .V =
            EmitSS.U :: St .V := by
        simp [Function.update_self]
      have h1 :
          TM2.step prog ⟨some .rdV, v, St⟩ =
            some ⟨some .rdV, true,
              update (update St .X ((List.replicate w true ++ false :: r).map Sym.bit)) .V
                (EmitSS.U :: St .V)⟩ := by
        simp [TM2.step, hstep]
      obtain ⟨v', S', hrun, hX', hV', hfr⟩ := ih true _ _ hX1'
      have hVf : S' .V = cnt EmitSS.U (w + 1) ++ St .V := by
        rw [hV', hS1V, ce_b_push_append, cnt_succ]
      have hframe : ∀ j, j ≠ .X → j ≠ .V → S' j = St j := by
        intro j hjX hjV
        rw [hfr j hjX hjV]
        exact (Function.update_of_ne hjV _ _).trans (Function.update_of_ne hjX _ _)
      exact ⟨v', S', Run.head h1 hrun, hX', hVf, hframe⟩

/-- **Reading an edge.** Let $u$ and $w$ be natural numbers, $r$ a list of bits, $v$ a Boolean
state and $S$ stack contents in which the stacks $U$ and $V$ are empty and stack $X$ holds, top
first, the bit symbols of $u$ copies of $\mathrm{true}$, then $\mathrm{false}$, then $w$ copies of
$\mathrm{true}$, then $\mathrm{false}$, then $r$. Then $u + w + 2$ steps of the BINARY CSP
emitter lead from label $\mathrm{rdU}$ with state $v$ and stacks $S$ to label $\mathrm{cmp}$ with
some state and some stacks $S'$ such that $S'(X)$ holds the bit symbols of $r$, $S'(U)$ and
$S'(V)$ hold exactly $u$ and $w$ copies of the counter unit, and every stack other than $X$, $U$
and $V$ is unchanged. -/
theorem pair_some (u w : ℕ) (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X =
      (List.replicate u true ++ false :: (List.replicate w true ++ false :: r)).map Sym.bit)
    (hU : St .U = []) (hV : St .V = []) :
    ∃ v' S', Run prog (u + w + 2) ⟨some .rdU, v, St⟩ ⟨some .cmp, v', S'⟩ ∧
      S' .X = r.map Sym.bit ∧ S' .U = cnt EmitSS.U u ∧ S' .V = cnt EmitSS.U w ∧
      ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S' j = St j := by
  obtain ⟨v₁, S₁, hrun1, hX1, hU1, hfr1⟩ :=
    ce_b_rdU_some u v St (List.replicate w true ++ false :: r) hX
  have hU1' : S₁ .U = cnt EmitSS.U u := by simp [hU1, hU]
  have hV1 : S₁ .V = [] := by
    have e := hfr1 .V (by decide : K.V ≠ K.X) (by decide : K.V ≠ K.U)
    rwa [hV] at e
  obtain ⟨v₂, S₂, hrun2, hX2, hV2, hfr2⟩ := ce_b_rdV_some w v₁ S₁ r hX1
  have hV2' : S₂ .V = cnt EmitSS.U w := by simp [hV2, hV1]
  have hU2 : S₂ .U = cnt EmitSS.U u := by
    have e := hfr2 .U (by decide : K.U ≠ K.X) (by decide : K.U ≠ K.V)
    simp [e, hU1']
  have hrun : Run prog (u + w + 2) ⟨some .rdU, v, St⟩ ⟨some .cmp, v₂, S₂⟩ := by
    have h := Run.trans hrun1 hrun2
    have he : u + 1 + (w + 1) = u + w + 2 := by omega
    rwa [he] at h
  have hframe : ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S₂ j = St j := by
    intro j hjX hjU hjV
    rw [hfr2 j hjX hjV, hfr1 j hjX hjU]
  exact ⟨v₂, S₂, hrun, hX2, hU2, hV2', hframe⟩

/-- The first endpoint parse failing. -/
private theorem ce_b_rdU_none : ∀ (r : List Bool), readUnaryLength r = none →
    ∀ (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
    ∃ v' S', Run prog (r.length + 1) ⟨some .rdU, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ .U → S' j = St j := by
  intro r
  induction r with
  | nil =>
      intro _ v St hX
      have hstep : TM2.stepAux (prog .rdU) v St = ⟨some .bad, true, St⟩ := by
        simp [prog, TM2.stepAux, hX, List.map_nil]
      refine ⟨true, St, ?_, fun j _ _ => rfl⟩
      simpa [List.length_nil] using Run.single hstep
  | cons b r ih =>
      intro h v St hX
      cases b with
      | false =>
          have hsome : readUnaryLength (false :: r) = some (0, r) := rfl
          rw [hsome] at h
          simp at h
      | true =>
          have hrr : readUnaryLength r = none := by
            have h2 :
                readUnaryLength (true :: r) =
                  (readUnaryLength r).map fun res => (res.1 + 1, res.2) := rfl
            rwa [h2, Option.map_eq_none_iff] at h
          have hX1 : St .X = Sym.bit true :: r.map Sym.bit := by
            simp [hX, List.map_cons]
          have hstep :
              TM2.stepAux (prog .rdU) v St =
                ⟨some .rdU, true,
                  update (update St .X (r.map Sym.bit)) .U (EmitSS.U :: St .U)⟩ := by
            simp [prog, TM2.stepAux, hX1, Function.update_of_ne]
          have hX1' :
              (update (update St .X (r.map Sym.bit)) .U (EmitSS.U :: St .U)) .X =
              r.map Sym.bit := by
            simp [Function.update_self, Function.update_of_ne]
          have h1 :
              TM2.step prog ⟨some .rdU, v, St⟩ =
                some ⟨some .rdU, true,
                  update (update St .X (r.map Sym.bit)) .U (EmitSS.U :: St .U)⟩ := by
            simp [TM2.step, hstep]
          obtain ⟨v', S', hrun, hfr⟩ := ih hrr true _ hX1'
          have hlen : r.length + 1 + 1 = (true :: r).length + 1 := by
            rw [List.length_cons]
          have hrun' := Run.of_eq (Run.head h1 hrun) hlen
          have hframe : ∀ j, j ≠ .X → j ≠ .U → S' j = St j := by
            intro j hjX hjU
            rw [hfr j hjX hjU]
            exact (Function.update_of_ne hjU _ _).trans (Function.update_of_ne hjX _ _)
          exact ⟨v', S', hrun', hframe⟩

/-- The second endpoint parse failing. -/
private theorem ce_b_rdV_none : ∀ (r : List Bool), readUnaryLength r = none →
    ∀ (v : Bool) (St : ∀ k, List (Γ k)), St .X = r.map Sym.bit →
    ∃ v' S', Run prog (r.length + 1) ⟨some .rdV, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ .V → S' j = St j := by
  intro r
  induction r with
  | nil =>
      intro _ v St hX
      have hstep : TM2.stepAux (prog .rdV) v St = ⟨some .bad, true, St⟩ := by
        simp [prog, TM2.stepAux, hX, List.map_nil]
      refine ⟨true, St, ?_, fun j _ _ => rfl⟩
      simpa [List.length_nil] using Run.single hstep
  | cons b r ih =>
      intro h v St hX
      cases b with
      | false =>
          have hsome : readUnaryLength (false :: r) = some (0, r) := rfl
          rw [hsome] at h
          simp at h
      | true =>
          have hrr : readUnaryLength r = none := by
            have h2 :
                readUnaryLength (true :: r) =
                  (readUnaryLength r).map fun res => (res.1 + 1, res.2) := rfl
            rwa [h2, Option.map_eq_none_iff] at h
          have hX1 : St .X = Sym.bit true :: r.map Sym.bit := by
            simp [hX, List.map_cons]
          have hstep :
              TM2.stepAux (prog .rdV) v St =
                ⟨some .rdV, true,
                  update (update St .X (r.map Sym.bit)) .V (EmitSS.U :: St .V)⟩ := by
            simp [prog, TM2.stepAux, hX1, Function.update_of_ne]
          have hX1' :
              (update (update St .X (r.map Sym.bit)) .V (EmitSS.U :: St .V)) .X =
              r.map Sym.bit := by
            simp [Function.update_self, Function.update_of_ne]
          have h1 :
              TM2.step prog ⟨some .rdV, v, St⟩ =
                some ⟨some .rdV, true,
                  update (update St .X (r.map Sym.bit)) .V (EmitSS.U :: St .V)⟩ := by
            simp [TM2.step, hstep]
          obtain ⟨v', S', hrun, hfr⟩ := ih hrr true _ hX1'
          have hlen : r.length + 1 + 1 = (true :: r).length + 1 := by
            rw [List.length_cons]
          have hrun' := Run.of_eq (Run.head h1 hrun) hlen
          have hframe : ∀ j, j ≠ .X → j ≠ .V → S' j = St j := by
            intro j hjX hjV
            rw [hfr j hjX hjV]
            exact (Function.update_of_ne hjV _ _).trans (Function.update_of_ne hjX _ _)
          exact ⟨v', S', hrun', hframe⟩

/-- **An edge cut off by the end of the input.** Let $r$ be a list of bits on which reading a
unary length prefix fails, or returns some number and a rest on which reading a unary length
prefix fails. Then for every Boolean state $v$ and all stack contents $S$ whose stack $X$ holds
the bit symbols of $r$, top first, $|r| + 1$ steps of the BINARY CSP emitter lead from label
$\mathrm{rdU}$ with state $v$ and stacks $S$ to label $\mathrm{bad}$ with some state and some
stacks that agree with $S$ on every stack other than $X$, $U$ and $V$. -/
theorem pair_none (r : List Bool)
    (h : readUnaryLength r = none ∨
      ∃ u r', readUnaryLength r = some (u, r') ∧ readUnaryLength r' = none)
    (v : Bool) (St : ∀ k, List (Γ k)) (hX : St .X = r.map Sym.bit) :
    ∃ v' S', Run prog (r.length + 1) ⟨some .rdU, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S' j = St j := by
  cases h with
  | inl hnone =>
      obtain ⟨v', S', hrun, hfr⟩ := ce_b_rdU_none r hnone v St hX
      refine ⟨v', S', hrun, ?_⟩
      intro j hjX hjU _
      exact hfr j hjX hjU
  | inr hex =>
      obtain ⟨u, r', h₁, h₂⟩ := hex
      have hr : r = List.replicate u true ++ false :: r' :=
        (readUnaryLength_eq_some_iff r u r').mp h₁
      have hXr : St .X = (List.replicate u true ++ false :: r').map Sym.bit := by
        rwa [hr] at hX
      have hlen : u + 1 + (r'.length + 1) = r.length + 1 := by
        rw [hr]
        simp
        omega
      obtain ⟨v₁, S₁, hrun1, hX1, _, hfr1⟩ :=
        ce_b_rdU_some u v St r' hXr
      obtain ⟨v₂, S₂, hrun2, hfr2⟩ := ce_b_rdV_none r' h₂ v₁ S₁ hX1
      have hrun : Run prog (r.length + 1) ⟨some .rdU, v, St⟩ ⟨some .bad, v₂, S₂⟩ := by
        have h := Run.trans hrun1 hrun2
        rwa [hlen] at h
      have hframe : ∀ j, j ≠ .X → j ≠ .U → j ≠ .V → S₂ j = St j := by
        intro j hjX hjU hjV
        rw [hfr2 j hjX hjV, hfr1 j hjX hjU]
      exact ⟨v₂, S₂, hrun, hframe⟩

/-- The comparison outcome as an equality test. -/
private theorem ce_b_cmp_eq (u w : ℕ) :
    (compare u w == .eq) = decide (u = w) := by
  by_cases h : u = w
  · subst h
    have hc : compare u u = .eq := Nat.compare_eq_eq.mpr rfl
    have hbeq : (compare u u == .eq) = true := beq_of_eq hc
    simp
  · have hne : compare u w ≠ .eq := fun hc => h (Nat.compare_eq_eq.mp hc)
    have hbeq : (compare u w == .eq) = false := beq_false_of_ne hne
    simp [hbeq, h]

/-- **Comparing the endpoints.** Let $u$ and $w$ be natural numbers, $v$ a Boolean state and $S$
stack contents in which $U$ and $V$ hold exactly $u$ and $w$ copies of the counter unit and
$H_c$ and $S_c$ are empty. Then for some state $v'$, exactly $3 \min(u, w) + 3 + [u \ne w]$ steps
of the BINARY CSP emitter lead from label $\mathrm{cmp}$ with state $v$ and stacks $S$ to label
$\mathrm{rel}(e)$ with state $v'$ and the same stacks $S$, where $e$ is true exactly when $u = w$,
and $[u \ne w]$ is $1$ if $u \ne w$ and $0$ otherwise. -/
theorem cmp_step (u w : ℕ) (v : Bool) (St : ∀ k, List (Γ k)) (hU : St .U = cnt EmitSS.U u)
    (hV : St .V = cnt EmitSS.U w) (hH : St .Hc = []) (hS : St .Sc = []) :
    ∃ v', Run prog (3 * min u w + 3 + (if u = w then 0 else 1)) ⟨some .cmp, v, St⟩
      ⟨some (.rel (decide (u = w))), v', St⟩ := by
  have hrun :=
    cmp_run (M := prog) (a := .U) (b := .V) (ta := .Hc) (tb := .Sc)
      (ua := EmitSS.U) (ub := EmitSS.U) (uta := EmitSS.U) (utb := EmitSS.U)
      (self := .cmp) (r := .rc) (rB := .rcB) (out := fun o => .rel (o == .eq))
      rfl (fun o => rfl) (fun o => rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) u w v St hU hV hH hS
  simp only [ce_b_cmp_eq] at hrun
  exact ⟨_, hrun⟩

/-- **Writing the relation bits.** For bits $e$ and $v$ and stack contents $S$, one step of the
BINARY CSP emitter leads from label $\mathrm{rel}(e)$ with state $v$ and stacks $S$ to label
$\mathrm{mvV}$ with state $v$ and the stacks $S$ in which the relation bits of $e$ are prepended
to $\mathrm{un}(O)$. -/
theorem rel_run (e v : Bool) (St : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some (.rel e), v, St⟩
      ⟨some .mvV, v, update St (.un .O) (relBits e ++ St (.un .O))⟩ := by
  exact emitR_run rfl v St

/-- The embedding map is the identity on embedded stacks. -/
private theorem ce_c_unEmb_map (k : EmitSS.K) (l : List (EmitSS.Γ k)) :
    l.map (unEmb.ι k) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : (unEmb.ι k) x = x := rfl
    have e1 : (x :: xs).map (unEmb.ι k)
        = (unEmb.ι k) x :: xs.map (unEmb.ι k) := List.map_cons
    have e2 : (unEmb.ι k) x :: xs.map (unEmb.ι k) = x :: xs :=
      congrArg₂ (· :: ·) h ih
    exact e1.trans e2

/-- Agreement of the embedded small state. -/
private theorem ce_c_agree (S₁ : ∀ k, List (Γ k)) :
    Agree unEmb (fun k => S₁ (.un k)) S₁ := by
  intro k
  exact (ce_c_unEmb_map k (S₁ (.un k))).symm

/-- The post-transfer state on the conversion's input stack. -/
private theorem ce_c_s1A (St : ∀ k, List (Γ k)) (n : ℕ) (clr : K)
    (hAclr : (.un .A : K) ≠ clr) (hA : St (.un .A) = []) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) (.un .A) =
      cnt EmitSS.U n := by
  have h1 : addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) (.un .A)
      = cnt EmitSS.U n ++ (update St clr []) (.un .A) :=
    addU_single_self _ _ _
  have h2 : (update St clr []) (.un .A) = St (.un .A) :=
    Function.update_of_ne hAclr _ _
  rw [h1, h2, hA, List.append_nil]

/-- The post-transfer small state, componentwise. -/
private theorem ce_c_s1 (St : ∀ k, List (Γ k)) (n : ℕ) (clr : K) (j : K)
    (hjC : j ≠ clr) (hjA : j ≠ .un .A) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) j = St j := by
  have h1 : addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) j
      = (update St clr []) j :=
    addU_single_ne _ _ _ hjA
  have h2 : (update St clr []) j = St j := Function.update_of_ne hjC _ _
  exact h1.trans h2

/-- Cleared stacks of the post-transfer state. -/
private theorem ce_c_s1clr (n : ℕ) (clr : K) (St : ∀ k, List (Γ k))
    (hclr : clr ≠ .un .A) :
    addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) clr = [] := by
  have h1 : addU [⟨.un .A, EmitSS.U⟩] n (update St clr []) clr
      = (update St clr []) clr :=
    addU_single_ne _ _ _ hclr
  have h2 : (update St clr []) clr = [] := by simp
  exact h1.trans h2

/-- **Writing the second endpoint in binary.** Let $w$ be a natural number, $\mathit{out}$ a list
of bits, $v$ a Boolean state and $S$ stack contents in which $V$ holds exactly $w$ copies of the
counter unit, the copies $\mathrm{un}(A)$, $\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty and
$\mathrm{un}(O)$ holds $\mathit{out}$. Then within at most $709 w + 306$ steps the BINARY CSP
emitter goes from label $\mathrm{mvV}$ with state $v$ and stacks $S$ to label $\mathrm{mvU}$ with
some state and some stacks $S'$ in which $\mathrm{un}(O)$ holds the self-delimiting frame of the
binary representation of $w$ followed by $\mathit{out}$, the stacks $V$, $\mathrm{un}(A)$,
$\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty, and every stack other than these four and
$\mathrm{un}(O)$ is unchanged. -/
theorem conv_v (w : ℕ) (out : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hV : St .V = cnt EmitSS.U w) (hA : St (.un .A) = []) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) :
    ∃ v' S', RunLe prog (709 * w + 306) ⟨some .mvV, v, St⟩ ⟨some .mvU, v', S'⟩ ∧
      S' (.un .O) = delimit (Computability.encodeNat w) ++ out ∧ S' .V = [] ∧
      S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ .V → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → S' j = St j := by
  have hx : Run prog (w + 1) ⟨some .mvV, v, St⟩
      ⟨some (.binV (.emit .hv)), Flag.tag false,
        addU [⟨.un .A, EmitSS.U⟩] w (update St .V [])⟩ :=
    xfer_run (M := prog) (self := .mvV) (next := .binV (.emit .hv)) (k := .V)
      (ps := [⟨.un .A, EmitSS.U⟩]) rfl (single_nodupKeys EmitSS.U) (by decide) EmitSS.U
      w v St hV
  have hA₁ : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un .A) =
      cnt EmitSS.U w :=
    ce_c_s1A St w .V (by decide) hA
  have hH₁ : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un .H) = [] :=
    (ce_c_s1 St w .V (.un .H) (by decide) (by decide)).trans hH
  have hT₁ : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un .T) = [] :=
    (ce_c_s1 St w .V (.un .T) (by decide) (by decide)).trans hT
  have hO₁ : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un .O) = out :=
    (ce_c_s1 St w .V (.un .O) (by decide) (by decide)).trans hO
  have hV₁ : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) .V = [] :=
    ce_c_s1clr w .V St (by decide)
  obtain ⟨U, hrun, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed w out
    (Flag.tag false)
    (fun k => addU [(⟨K.un EmitSS.K.A, EmitSS.U⟩ : Σ k, Γ k)] w (update St .V []) (.un k)) hA₁
    hH₁ hT₁ hO₁
  obtain ⟨T', hrunE, hAgree, hFrame⟩ :=
    runLe_embed (E := unEmb) (φ := binVLabel) embeds_binV hrun
      (ce_c_agree (addU [⟨.un .A, EmitSS.U⟩] w (update St .V [])))
  have hle : RunLe prog (w + 1) ⟨some .mvV, v, St⟩
      ⟨some (.binV (.emit .hv)), Flag.tag false,
        addU [⟨.un .A, EmitSS.U⟩] w (update St .V [])⟩ :=
    Run.le hx le_rfl
  have htot : RunLe prog ((w + 1) + (708 * w + 304)) ⟨some .mvV, v, St⟩
      ⟨some .mvU, false, T'⟩ :=
    RunLe.trans hle hrunE
  have hbound : (w + 1) + (708 * w + 304) ≤ 709 * w + 306 := by omega
  have hT : ∀ k, T' (.un k) = U k :=
    fun k => (hAgree k).trans (ce_c_unEmb_map k (U k))
  refine ⟨false, T', RunLe.mono htot hbound, (hT .O).trans hUO,
    (hFrame .V (fun k => by cases k <;> decide)).trans hV₁, (hT .A).trans hUA,
    (hT .H).trans hUH, (hT .T).trans hUT, ?_⟩
  intro j hjV hjA hjH hjT hjO
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact (hFrame .X (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .X (by decide) (by decide))
  · exact (hFrame .O (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .O (by decide) (by decide))
  · exact (hFrame .N (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .N (by decide) (by decide))
  · exact (hFrame .U (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .U (by decide) (by decide))
  · exact absurd rfl hjV
  · exact (hFrame .Hc (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .Hc (by decide) (by decide))
  · exact (hFrame .Sc (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .Sc (by decide) (by decide))
  · exact (hFrame .Z (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St w .V .Z (by decide) (by decide))
  · have hkA : k ≠ .A := fun h => hjA (congrArg K.un h)
    have hkH : k ≠ .H := fun h => hjH (congrArg K.un h)
    have hkT : k ≠ .T := fun h => hjT (congrArg K.un h)
    have hkO : k ≠ .O := fun h => hjO (congrArg K.un h)
    have hUk : U k = addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un k) :=
      hUf k hkA hkH hkT hkO
    have hSk : addU [⟨.un .A, EmitSS.U⟩] w (update St .V []) (.un k)
        = St (.un k) :=
      ce_c_s1 St w .V (.un k) (by simp) (fun h => hkA (K.un.inj h))
    exact (hT k).trans (hUk.trans hSk)

/-- **Writing the first endpoint in binary.** Let $u$ be a natural number, $\mathit{out}$ a list
of bits, $v$ a Boolean state and $S$ stack contents in which $U$ holds exactly $u$ copies of the
counter unit, the copies $\mathrm{un}(A)$, $\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty and
$\mathrm{un}(O)$ holds $\mathit{out}$. Then within at most $709 u + 306$ steps the BINARY CSP
emitter goes from label $\mathrm{mvU}$ with state $v$ and stacks $S$ to label $\mathrm{frm}$ with
some state and some stacks $S'$ in which $\mathrm{un}(O)$ holds the self-delimiting frame of the
binary representation of $u$ followed by $\mathit{out}$, the stacks $U$, $\mathrm{un}(A)$,
$\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty, and every stack other than these four and
$\mathrm{un}(O)$ is unchanged. -/
theorem conv_u (u : ℕ) (out : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hU : St .U = cnt EmitSS.U u) (hA : St (.un .A) = []) (hH : St (.un .H) = [])
    (hT : St (.un .T) = []) (hO : St (.un .O) = out) :
    ∃ v' S', RunLe prog (709 * u + 306) ⟨some .mvU, v, St⟩ ⟨some .frm, v', S'⟩ ∧
      S' (.un .O) = delimit (Computability.encodeNat u) ++ out ∧ S' .U = [] ∧
      S' (.un .A) = [] ∧ S' (.un .H) = [] ∧ S' (.un .T) = [] ∧
      ∀ j, j ≠ .U → j ≠ .un .A → j ≠ .un .H → j ≠ .un .T → j ≠ .un .O → S' j = St j := by
  have hx : Run prog (u + 1) ⟨some .mvU, v, St⟩
      ⟨some (.binU (.emit .hv)), Flag.tag false,
        addU [⟨.un .A, EmitSS.U⟩] u (update St .U [])⟩ :=
    xfer_run (M := prog) (self := .mvU) (next := .binU (.emit .hv)) (k := .U)
      (ps := [⟨.un .A, EmitSS.U⟩]) rfl (single_nodupKeys EmitSS.U) (by decide) EmitSS.U
      u v St hU
  have hA₁ : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un .A) =
      cnt EmitSS.U u :=
    ce_c_s1A St u .U (by decide) hA
  have hH₁ : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un .H) = [] :=
    (ce_c_s1 St u .U (.un .H) (by decide) (by decide)).trans hH
  have hT₁ : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un .T) = [] :=
    (ce_c_s1 St u .U (.un .T) (by decide) (by decide)).trans hT
  have hO₁ : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un .O) = out :=
    (ce_c_s1 St u .U (.un .O) (by decide) (by decide)).trans hO
  have hU₁ : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) .U = [] :=
    ce_c_s1clr u .U St (by decide)
  obtain ⟨U, hrun, hUO, hUA, hUH, hUT, hUf⟩ := UnaryNat.run_framed u out
    (Flag.tag false)
    (fun k => addU [(⟨K.un EmitSS.K.A, EmitSS.U⟩ : Σ k, Γ k)] u (update St .U []) (.un k)) hA₁
    hH₁ hT₁ hO₁
  obtain ⟨T', hrunE, hAgree, hFrame⟩ :=
    runLe_embed (E := unEmb) (φ := binULabel) embeds_binU hrun
      (ce_c_agree (addU [⟨.un .A, EmitSS.U⟩] u (update St .U [])))
  have hle : RunLe prog (u + 1) ⟨some .mvU, v, St⟩
      ⟨some (.binU (.emit .hv)), Flag.tag false,
        addU [⟨.un .A, EmitSS.U⟩] u (update St .U [])⟩ :=
    Run.le hx le_rfl
  have htot : RunLe prog ((u + 1) + (708 * u + 304)) ⟨some .mvU, v, St⟩
      ⟨some .frm, false, T'⟩ :=
    RunLe.trans hle hrunE
  have hbound : (u + 1) + (708 * u + 304) ≤ 709 * u + 306 := by omega
  have hT : ∀ k, T' (.un k) = U k :=
    fun k => (hAgree k).trans (ce_c_unEmb_map k (U k))
  refine ⟨false, T', RunLe.mono htot hbound, (hT .O).trans hUO,
    (hFrame .U (fun k => by cases k <;> decide)).trans hU₁, (hT .A).trans hUA,
    (hT .H).trans hUH, (hT .T).trans hUT, ?_⟩
  intro j hjU hjA hjH hjT hjO
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | k
  · exact (hFrame .X (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .X (by decide) (by decide))
  · exact (hFrame .O (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .O (by decide) (by decide))
  · exact (hFrame .N (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .N (by decide) (by decide))
  · exact absurd rfl hjU
  · exact (hFrame .V (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .V (by decide) (by decide))
  · exact (hFrame .Hc (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .Hc (by decide) (by decide))
  · exact (hFrame .Sc (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .Sc (by decide) (by decide))
  · exact (hFrame .Z (fun k => by cases k <;> decide)).trans
      (ce_c_s1 St u .U .Z (by decide) (by decide))
  · have hkA : k ≠ .A := fun h => hjA (congrArg K.un h)
    have hkH : k ≠ .H := fun h => hjH (congrArg K.un h)
    have hkT : k ≠ .T := fun h => hjT (congrArg K.un h)
    have hkO : k ≠ .O := fun h => hjO (congrArg K.un h)
    have hUk : U k = addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un k) :=
      hUf k hkA hkH hkT hkO
    have hSk : addU [⟨.un .A, EmitSS.U⟩] u (update St .U []) (.un k)
        = St (.un k) :=
      ce_c_s1 St u .U (.un k) (by simp) (fun h => hkA (K.un.inj h))
    exact (hT k).trans (hUk.trans hSk)

/-- **Framing a constraint.** For a list $p$ of bits, a Boolean state $v$ and stack contents $S$
in which $\mathrm{un}(O)$ holds $p$, exactly $|p| + 1$ steps of the BINARY CSP emitter lead from
label $\mathrm{frm}$ with state $v$ and stacks $S$ to label $\mathrm{ed}$ with some state and some
stacks $S'$ in which $\mathrm{un}(O)$ is empty, $Z$ holds the reverse of the self-delimiting frame
of $p$ followed by the old contents of $Z$, and every other stack is unchanged. -/
theorem frm_run (p : List Bool) (v : Bool) (St : ∀ k, List (Γ k)) (hO : St (.un .O) = p) :
    ∃ v' S', Run prog (p.length + 1) ⟨some .frm, v, St⟩ ⟨some .ed, v', S'⟩ ∧
      S' (.un .O) = [] ∧ S' .Z = (delimit p).reverse ++ St .Z ∧
      ∀ j, j ≠ .un .O → j ≠ .Z → S' j = St j := by
  have hM : prog .frm = _ := rfl
  have hends : EndsBitBlock (some : Γ (.un .O) → Option Bool) [] := rfl
  have hSeq : St (.un .O) = p.map id ++ [] := by simp [hO, List.map_id]
  obtain ⟨S', hrun, ha, hb, hframe⟩ :=
    emitFrame_run hM (by decide) id (fun c => rfl) p [] v St hends hSeq
  refine ⟨false, S', hrun, ha, ?_, hframe⟩
  simpa [List.map_id] using hb

/-- **Writing the output.** Let $n$ be a natural number, $F$ a list of bits, $v$ a Boolean state
and $S$ stack contents in which $Z$ holds the reverse of $F$, $O$ is empty and $N$ holds exactly
$n$ copies of the counter unit. Then exactly $|F| + n + 3$ steps of the BINARY CSP emitter lead
from label $\mathrm{fin}$ with state $v$ and stacks $S$ to label $\mathrm{done}$ with some state
and some stacks $S'$ in which $O$ holds $n$ copies of the domain block, then $\mathrm{false}$,
then $F$. -/
theorem fin_run (n : ℕ) (F : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hZ : St .Z = F.reverse) (hO : St .O = []) (hN : St .N = cnt EmitSS.U n) :
    ∃ v' S', Run prog (F.length + n + 3) ⟨some .fin, v, St⟩ ⟨some .done, v', S'⟩ ∧
      S' .O = rep colBlk n ++ false :: F := by
  have hfin : prog .fin = _ := rfl
  have hSeq : St .Z = F.reverse ++ [] := by simp [hZ]
  have hbb : IsBitBlock (some : Γ .Z → Option Bool) F.reverse F.reverse := rfl
  have hends : EndsBitBlock (some : Γ .Z → Option Bool) [] := rfl
  obtain ⟨v1, S1, hrun1, ha1, hb1, hfr1⟩ :=
    moveB_run hfin (by decide) F.reverse F.reverse [] v St hSeq hbb hends
  have hb1' : S1 .O = F := by simp [hb1, hO, List.map_id, List.reverse_reverse]
  have hN1 : S1 .N = cnt EmitSS.U n := by rw [hfr1 .N (by decide) (by decide), hN]
  have hfz : prog .fz = _ := rfl
  have hrun2 := emit_run hfz v1 S1
  have hfD : prog .fD = _ := rfl
  have hNO : K.N ≠ K.O := by decide
  have hN2 : (update S1 .O ([false].reverse ++ S1 .O)) .N = cnt EmitSS.U n :=
    (Function.update_of_ne hNO _ _).trans hN1
  have hrun3 := xferE_run hfD (by decide) EmitSS.U n v1
    (update S1 .O ([false].reverse ++ S1 .O)) hN2
  have hcount : (F.reverse.length + 1 + 1) + (n + 1) = F.length + n + 3 := by
    rw [List.length_reverse]; omega
  refine ⟨_, _, Run.of_eq (Run.trans (Run.trans hrun1 hrun2) hrun3) hcount, ?_⟩
  simp [Function.update, hb1']

/-- **Writing the infeasible instance.** For a Boolean state $v$ and stack contents $S$, one step
of the BINARY CSP emitter leads from label $\mathrm{bad}$ with state $v$ and stacks $S$ to label
$\mathrm{done}$ with state $v$ and the stacks $S$ in which
$(\mathrm{true}, \mathrm{false}, \mathrm{false})$ is prepended to $O$. -/
theorem bad_run (v : Bool) (St : ∀ k, List (Γ k)) :
    Run prog 1 ⟨some .bad, v, St⟩
      ⟨some .done, v, update St .O ([true, false, false] ++ St .O)⟩ := by
  have hbad : prog .bad = _ := rfl
  exact emitR_run hbad v St

/-! ### Composition -/

/-- The edge dispatcher on a nonempty remaining input. -/
private theorem ce_e_ed_some (v : Bool) (St : ∀ k, List (Γ k))
    (hne : (St .X).head?.isNone = false) :
    TM2.stepAux (prog .ed) v St = ⟨some .rdU, false, St⟩ := by
  simp only [prog, TM2.stepAux, hne, id_eq, Bool.cond_false]

/-- **One edge.** Let $u$ and $w$ be natural numbers, $r$ a list of bits, $v$ a Boolean state and
$S$ clean stack contents in which stack $X$ holds, top first, the bit symbols of $u$ copies of
$\mathrm{true}$, then $\mathrm{false}$, then $w$ copies of $\mathrm{true}$, then
$\mathrm{false}$, then $r$. Then within at most $720 (u + w + 2)$ steps the BINARY CSP emitter
goes from label $\mathrm{ed}$ with state $v$ and stacks $S$ back to label $\mathrm{ed}$ with some
state and some clean stacks $S'$ in which $X$ holds the bit symbols of $r$; $Z$ holds the reverse
of the self-delimiting frame of the canonical encoding of the constraint $(u, w, R)$, where $R$
is the relation of the edge constraint of $u$ and $w$, followed by the old contents of $Z$; and
$O$ and $N$ are unchanged. -/
theorem edge_run (u w : ℕ) (r : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X =
      (List.replicate u true ++ false :: (List.replicate w true ++ false :: r)).map Sym.bit)
    (hc : Clean St) :
    ∃ v' S', RunLe prog (720 * (u + w + 2)) ⟨some .ed, v, St⟩ ⟨some .ed, v', S'⟩ ∧
      S' .X = r.map Sym.bit ∧ Clean S' ∧
      S' .Z = (delimit (bitEncode (u, w, cspEdgeRel u w))).reverse ++ St .Z ∧
      S' .O = St .O ∧ S' .N = St .N := by
  obtain ⟨a, as, ha⟩ : ∃ a as, List.replicate u true ++
      false :: (List.replicate w true ++ false :: r) = a :: as := by
    cases u with
    | zero => exact ⟨false, _, rfl⟩
    | succ n => exact ⟨true, _, rfl⟩
  have hpeek : (St .X).head?.isNone = false := by
    rw [hX, ha]
    rfl
  have h0 : RunLe prog 1 ⟨some .ed, v, St⟩ ⟨some .rdU, false, St⟩ :=
    (Run.single (ce_e_ed_some v St hpeek)).le le_rfl
  obtain ⟨hcU, hcV, hcH, hcS, hcun⟩ := hc
  obtain ⟨v₁, S₁, hpair, hX₁, hU₁, hV₁, hfr₁⟩ :=
    pair_some u w r false St hX hcU hcV
  have hH₁ : S₁ .Hc = [] := by
    rw [hfr₁ .Hc (by decide) (by decide) (by decide)]
    exact hcH
  have hS₁ : S₁ .Sc = [] := by
    rw [hfr₁ .Sc (by decide) (by decide) (by decide)]
    exact hcS
  obtain ⟨v₂, hcmp⟩ := cmp_step u w v₁ S₁ hU₁ hV₁ hH₁ hS₁
  have hcmp' : RunLe prog (3 * (u + w) + 4) ⟨some .cmp, v₁, S₁⟩
      ⟨some (.rel (decide (u = w))), v₂, S₁⟩ := by
    refine RunLe.mono (hcmp.le le_rfl) ?_
    split <;> omega
  have hrel := rel_run (decide (u = w)) v₂ S₁
  have hO₁ : S₁ (.un .O) = [] := by
    rw [hfr₁ (.un .O) (by decide) (by decide) (by decide)]
    exact hcun .O
  have hout : relBits (decide (u = w)) ++ S₁ (.un .O) =
      relBits (decide (u = w)) := by
    rw [hO₁, List.append_nil]
  have hV₂ : update S₁ (.un .O)
      (relBits (decide (u = w)) ++ S₁ (.un .O)) .V =
      cnt EmitSS.U w := by
    rw [Function.update_of_ne (a := K.V) (a' := K.un .O) (by decide) _ _]
    exact hV₁
  have hA₂ : update S₁ (.un .O)
      (relBits (decide (u = w)) ++ S₁ (.un .O)) (.un .A) = [] := by
    rw [Function.update_of_ne (a := K.un .A) (a' := K.un .O) (by decide) _ _,
      hfr₁ (.un .A) (by decide) (by decide) (by decide)]
    exact hcun .A
  have hH₂ : update S₁ (.un .O)
      (relBits (decide (u = w)) ++ S₁ (.un .O)) (.un .H) = [] := by
    rw [Function.update_of_ne (a := K.un .H) (a' := K.un .O) (by decide) _ _,
      hfr₁ (.un .H) (by decide) (by decide) (by decide)]
    exact hcun .H
  have hT₂ : update S₁ (.un .O)
      (relBits (decide (u = w)) ++ S₁ (.un .O)) (.un .T) = [] := by
    rw [Function.update_of_ne (a := K.un .T) (a' := K.un .O) (by decide) _ _,
      hfr₁ (.un .T) (by decide) (by decide) (by decide)]
    exact hcun .T
  have hO₂ : update S₁ (.un .O)
      (relBits (decide (u = w)) ++ S₁ (.un .O)) (.un .O) =
      relBits (decide (u = w)) :=
    (Function.update_self _ _ _).trans hout
  obtain ⟨v₃, S₃, hcv, hO₃, hV₃, hA₃, hH₃, hT₃, hfr₃⟩ :=
    conv_v w (relBits (decide (u = w))) v₂
      (update S₁ (.un .O) (relBits (decide (u = w)) ++ S₁ (.un .O)))
      hV₂ hA₂ hH₂ hT₂ hO₂
  have hU₃ : S₃ .U = cnt EmitSS.U u := by
    rw [hfr₃ .U (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.U) (a' := K.un .O) (by decide) _ _]
    exact hU₁
  obtain ⟨v₄, S₄, hcu, hO₄, hU₄, hA₄, hH₄, hT₄, hfr₄⟩ :=
    conv_u u (delimit (Computability.encodeNat w) ++ relBits (decide (u = w)))
      v₃ S₃ hU₃ hA₃ hH₃ hT₃ hO₃
  obtain ⟨v₅, S₅, hfrm, hUO₅, hZ₅, hfr₅⟩ :=
    frm_run (delimit (Computability.encodeNat u) ++
      (delimit (Computability.encodeNat w) ++ relBits (decide (u = w))))
      v₄ S₄ hO₄
  have hX₅ : S₅ .X = r.map Sym.bit := by
    rw [hfr₅ .X (by decide) (by decide),
      hfr₄ .X (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .X (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.X) (a' := K.un .O) (by decide) _ _]
    exact hX₁
  have hO₅ : S₅ .O = St .O := by
    rw [hfr₅ .O (by decide) (by decide),
      hfr₄ .O (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .O (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.O) (a' := K.un .O) (by decide) _ _,
      hfr₁ .O (by decide) (by decide) (by decide)]
  have hN₅ : S₅ .N = St .N := by
    rw [hfr₅ .N (by decide) (by decide),
      hfr₄ .N (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .N (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.N) (a' := K.un .O) (by decide) _ _,
      hfr₁ .N (by decide) (by decide) (by decide)]
  have hU₅ : S₅ .U = [] := by
    rw [hfr₅ .U (by decide) (by decide)]
    exact hU₄
  have hV₅ : S₅ .V = [] := by
    rw [hfr₅ .V (by decide) (by decide),
      hfr₄ .V (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hV₃
  have hHc₅ : S₅ .Hc = [] := by
    rw [hfr₅ .Hc (by decide) (by decide),
      hfr₄ .Hc (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .Hc (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.Hc) (a' := K.un .O) (by decide) _ _]
    exact hH₁
  have hSc₅ : S₅ .Sc = [] := by
    rw [hfr₅ .Sc (by decide) (by decide),
      hfr₄ .Sc (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .Sc (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.Sc) (a' := K.un .O) (by decide) _ _]
    exact hS₁
  have hun₅ : ∀ k, S₅ (.un k) = [] := by
    intro k
    by_cases hkO : k = .O
    · subst hkO
      exact hUO₅
    · have e1 : S₅ (.un k) = S₄ (.un k) :=
        hfr₅ (K.un k) (fun h => hkO (K.un.inj h)) (by simp)
      rw [e1]
      by_cases hkA : k = .A
      · subst hkA
        exact hA₄
      · by_cases hkH : k = .H
        · subst hkH
          exact hH₄
        · by_cases hkT : k = .T
          · subst hkT
            exact hT₄
          · have e2 : S₄ (.un k) = S₃ (.un k) :=
                hfr₄ (K.un k) (by simp) (fun h => hkA (K.un.inj h))
                  (fun h => hkH (K.un.inj h)) (fun h => hkT (K.un.inj h))
                  (fun h => hkO (K.un.inj h))
            rw [e2]
            have e3 : S₃ (.un k) = update S₁ (.un .O)
                (relBits (decide (u = w)) ++ S₁ (.un .O)) (.un k) :=
              hfr₃ (K.un k) (by simp) (fun h => hkA (K.un.inj h))
                (fun h => hkH (K.un.inj h)) (fun h => hkT (K.un.inj h))
                (fun h => hkO (K.un.inj h))
            rw [e3, Function.update_of_ne (a := K.un k) (a' := K.un .O)
              (fun h => hkO (K.un.inj h)),
              hfr₁ (K.un k) (by simp) (by simp) (by simp)]
            exact hcun k
  have hZ₄ : S₄ .Z = St .Z := by
    rw [hfr₄ .Z (by decide) (by decide) (by decide) (by decide) (by decide),
      hfr₃ .Z (by decide) (by decide) (by decide) (by decide) (by decide),
      Function.update_of_ne (a := K.Z) (a' := K.un .O) (by decide) _ _,
      hfr₁ .Z (by decide) (by decide) (by decide)]
  have hpbit : delimit (Computability.encodeNat u) ++
      (delimit (Computability.encodeNat w) ++ relBits (decide (u = w))) =
      bitEncode (u, w, cspEdgeRel u w) := by
    rw [relBits_decide, bitEncode_edge]
  have hZ₅' : S₅ .Z =
      (delimit (bitEncode (u, w, cspEdgeRel u w))).reverse ++ St .Z := by
    rw [hZ₅, hpbit, hZ₄]
  have hrlen : (relBits (decide (u = w))).length ≤ 54 := by
    cases decide (u = w)
    · decide
    · decide
  have husize : u.size ≤ u + 1 := by
    rw [Nat.size_le]
    exact Nat.lt_of_le_of_lt (Nat.le_succ u) Nat.lt_two_pow_self
  have hwsize : w.size ≤ w + 1 := by
    rw [Nat.size_le]
    exact Nat.lt_of_le_of_lt (Nat.le_succ w) Nat.lt_two_pow_self
  have hrun : RunLe prog (720 * (u + w + 2)) ⟨some .ed, v, St⟩
      ⟨some .ed, v₅, S₅⟩ := by
    have h := h0.trans (hpair.le le_rfl)
    have h := h.trans hcmp'
    have h := h.trans (hrel.le le_rfl)
    have h := h.trans hcv
    have h := h.trans hcu
    have h := h.trans (hfrm.le le_rfl)
    refine RunLe.mono h ?_
    simp only [List.length_append, length_delimit,
      MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    omega
  exact ⟨v₅, S₅, hrun, hX₅, ⟨hU₅, hV₅, hHc₅, hSc₅, hun₅⟩, hZ₅', hO₅, hN₅⟩

/-- The edge dispatcher at the end of the input. -/
private theorem ce_e_ed_none (v : Bool) (St : ∀ k, List (Γ k))
    (hempty : (St .X).head?.isNone = true) :
    TM2.stepAux (prog .ed) v St = ⟨some .fin, true, St⟩ := by
  simp only [prog, TM2.stepAux, hempty, id_eq, Bool.cond_true]

/-- **All edges.** Let $es$ be a list of pairs of natural numbers, $v$ a Boolean state and $S$
clean stack contents in which stack $X$ holds the bit symbols of the edge bits of $es$. Then
within at most $720 m + 1$ steps, where $m$ is the number of edge bits of $es$, the BINARY CSP
emitter goes from label $\mathrm{ed}$ with state $v$ and stacks $S$ to label $\mathrm{fin}$ with
some state and some stacks $S'$ in which $Z$ holds the reverse of the concatenation, over the
pairs $(u, w)$ of $es$ in order, of the self-delimiting frames of the canonical encodings of the
constraints $(u, w, R)$, with $R$ the relation of the edge constraint of $u$ and $w$, followed by
the old contents of $Z$; and $O$ and $N$ are unchanged. -/
theorem edges_run (es : List (ℕ × ℕ)) : ∀ (v : Bool) (St : ∀ k, List (Γ k)),
    St .X = (edgeBits es).map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * (edgeBits es).length + 1) ⟨some .ed, v, St⟩
      ⟨some .fin, v', S'⟩ ∧
      S' .Z = (es.flatMap fun e => delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))).reverse ++
        St .Z ∧
      S' .O = St .O ∧ S' .N = St .N := by
  induction es with
  | nil =>
    intro v St hX hc
    have he0 : edgeBits [] = [] := by
      simp [edgeBits]
    have hpeek0 : (St .X).head?.isNone = true := by
      rw [hX, he0]
      rfl
    have hed0 : TM2.stepAux (prog .ed) v St = ⟨some .fin, true, St⟩ :=
      ce_e_ed_none v St hpeek0
    have hB : (1 : ℕ) ≤ 720 * (edgeBits []).length + 1 := by
      omega
    have hZ : St .Z = (([] : List (ℕ × ℕ)).flatMap fun e =>
        delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))).reverse ++
        St .Z := by
      simp [List.flatMap_nil]
    exact ⟨true, St, (Run.single hed0).le hB, hZ, rfl, rfl⟩
  | cons e es IH =>
    intro v St hX hc
    have heq : edgeBits (e :: es) = List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.flatMap_cons, List.append_assoc]
    have hXe : St .X = (List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ false :: edgeBits es)).map
        Sym.bit := by
      rw [hX, heq]
    obtain ⟨v₁, S₁, hedge, hX₁, hc₁, hZ₁, hO₁, hN₁⟩ :=
      edge_run e.1 e.2 (edgeBits es) v St hXe hc
    obtain ⟨v₂, S₂, hIH, hZ₂, hO₂, hN₂⟩ := IH v₁ S₁ hX₁ hc₁
    have hZ : S₂ .Z = (((e :: es).flatMap fun e =>
        delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))).reverse) ++
        St .Z := by
      rw [hZ₂, hZ₁]
      simp [List.flatMap_cons, List.reverse_append, List.append_assoc]
    have hO : S₂ .O = St .O := by
      rw [hO₂, hO₁]
    have hN : S₂ .N = St .N := by
      rw [hN₂, hN₁]
    have hrun : RunLe prog (720 * (edgeBits (e :: es)).length + 1)
        ⟨some .ed, v, St⟩ ⟨some .fin, v₂, S₂⟩ := by
      refine RunLe.mono (RunLe.trans hedge hIH) ?_
      rw [heq]
      simp only [List.length_append, List.length_cons,
        List.length_replicate]
      omega
    exact ⟨v₂, S₂, hrun, hZ, hO, hN⟩

/-- Reaching the failure label from a failed edge parse. -/
private theorem ce_e_bad_aux (n : ℕ) : ∀ (r : List Bool), r.length ≤ n →
    decodeEs r = none → ∀ (v : Bool) (St : ∀ k, List (Γ k)),
    St .X = r.map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * r.length + 3) ⟨some .ed, v, St⟩
      ⟨some .bad, v', S'⟩ ∧ S' .O = St .O := by
  induction n with
  | zero =>
    intro r hlen hnone v St hX hc
    cases r with
    | nil =>
      rw [decodeEs_nil] at hnone
      exact absurd hnone (by decide)
    | cons b bs =>
      simp only [List.length_cons] at hlen
      omega
  | succ n IH =>
    intro r hlen hnone v St hX hc
    by_cases hr0 : r = []
    · subst hr0
      rw [decodeEs_nil] at hnone
      exact absurd hnone (by decide)
    · have hmap : r.map Sym.bit ≠ [] := by
        intro hcon
        exact hr0 (List.map_eq_nil_iff.mp hcon)
      have hne : St .X ≠ [] := by
        rw [hX]
        exact hmap
      have hpeek : (St .X).head?.isNone = false := by
        cases hX' : St .X with
        | nil => exact absurd hX' hne
        | cons b bs =>
          rfl
      have h0 : RunLe prog 1 ⟨some .ed, v, St⟩
          ⟨some .rdU, false, St⟩ :=
        (Run.single (ce_e_ed_some v St hpeek)).le le_rfl
      cases h₁ : readUnaryLength r with
      | none =>
        obtain ⟨v₁, S₁, hpair, hfr⟩ :=
          pair_none r (Or.inl h₁) false St hX
        refine ⟨v₁, S₁, RunLe.mono (h0.trans (hpair.le le_rfl)) ?_, ?_⟩
        · omega
        · exact hfr .O (by decide) (by decide) (by decide)
      | some uv =>
        obtain ⟨u, r'⟩ := uv
        cases h₂ : readUnaryLength r' with
        | none =>
          obtain ⟨v₁, S₁, hpair, hfr⟩ :=
            pair_none r (Or.inr ⟨u, r', h₁, h₂⟩) false St hX
          refine ⟨v₁, S₁, RunLe.mono (h0.trans (hpair.le le_rfl)) ?_, ?_⟩
          · omega
          · exact hfr .O (by decide) (by decide) (by decide)
        | some wv =>
          obtain ⟨w, r''⟩ := wv
          have hEq := decodeEs_of_some_some h₁ h₂
          rw [hEq] at hnone
          have hnone'' : decodeEs r'' = none :=
            Option.map_eq_none_iff.mp hnone
          have hr1 := (readUnaryLength_eq_some_iff r u r').mp h₁
          have hr2 := (readUnaryLength_eq_some_iff r' w r'').mp h₂
          have hrEq : r = List.replicate u true ++
              false :: (List.replicate w true ++ false :: r'') := by
            rw [hr1, hr2]
          have hXedge : St .X = (List.replicate u true ++
              false :: (List.replicate w true ++ false :: r'')).map
              Sym.bit := by
            rw [hX, hrEq]
          obtain ⟨v₁, S₁, hedge, hX₁, hc₁, hZ₁, hO₁, hN₁⟩ :=
            edge_run u w r'' v St hXedge hc
          have hlen'' : r''.length ≤ n := by
            have hlt : r''.length < r.length := by
              rw [hrEq]
              simp only [List.length_append, List.length_cons,
                List.length_replicate]
              omega
            omega
          obtain ⟨v₂, S₂, hbad, hO₂⟩ :=
            IH r'' hlen'' hnone'' v₁ S₁ hX₁ hc₁
          refine ⟨v₂, S₂, RunLe.mono (hedge.trans hbad) ?_, ?_⟩
          · rw [hrEq]
            simp only [List.length_append, List.length_cons,
              List.length_replicate]
            omega
          · rw [hO₂, hO₁]

/-- **Undecodable edges.** Let $r$ be a list of bits on which the edge-list decoder fails. Then
for every Boolean state $v$ and all clean stack contents $S$ in which stack $X$ holds the bit
symbols of $r$, within at most $720 |r| + 3$ steps the BINARY CSP emitter goes from label
$\mathrm{ed}$ with state $v$ and stacks $S$ to label $\mathrm{bad}$ with some state and some stacks
in which $O$ is unchanged. -/
theorem edges_bad (r : List Bool) (h : decodeEs r = none) : ∀ (v : Bool) (St : ∀ k, List (Γ k)),
    St .X = r.map Sym.bit → Clean St →
    ∃ v' S', RunLe prog (720 * r.length + 3) ⟨some .ed, v, St⟩ ⟨some .bad, v', S'⟩ ∧
      S' .O = St .O := by
  intro v St hX hc
  exact ce_e_bad_aux r.length r le_rfl h v St hX hc

/-- **Run of the 3-COLOR to BINARY CSP machine.** Let $x$ be a bit string. Start the BINARY CSP
emitter at its start label with any state bit and with stacks in which the input stack $X$ holds
the bit symbols of $x$, first bit on top, and every other stack is empty. Then within at most
$1000 (|x| + 1)$ steps the machine reaches the label $\mathrm{done}$ with some state bit and
stacks in which the output stack $O$ holds, top first, the image of $x$ under the bit-string
reduction from 3-COLOR to BINARY CONSTRAINT SATISFACTION. -/
theorem run (x : List Bool) (v : Bool) (St : ∀ k, List (Γ k))
    (hX : St .X = x.map Sym.bit) (h0 : ∀ k, k ≠ .X → St k = []) :
    ∃ v' S', RunLe prog (1000 * (x.length + 1)) ⟨some start, v, St⟩ ⟨some .done, v', S'⟩ ∧
      S' .O = reduceCsp x := by
  cases hE : decodeE x with
  | some nx =>
    obtain ⟨n, es⟩ := nx
    have hxEq : encodeE n es = x := encodeE_of_decodeE hE
    have hxLen : x.length = n + 1 + (edgeBits es).length := by
      rw [← hxEq, encodeE_eq]
      simp only [List.length_append, List.length_cons,
        List.length_replicate]
      omega
    have hN0 : St .N = cnt EmitSS.U 0 := by
      simp [h0 .N (by decide)]
    have hXrd : St .X =
        (List.replicate n true ++ false :: edgeBits es).map Sym.bit := by
      rw [hX, ← hxEq, encodeE_eq]
    obtain ⟨v₁, S₁, hrd, hX₁, hN₁, hfr₁⟩ :=
      rdN_some n 0 v St (edgeBits es) hXrd hN0
    have hc₁ : Clean S₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hfr₁ .U (by decide) (by decide)]
        exact h0 .U (by decide)
      · rw [hfr₁ .V (by decide) (by decide)]
        exact h0 .V (by decide)
      · rw [hfr₁ .Hc (by decide) (by decide)]
        exact h0 .Hc (by decide)
      · rw [hfr₁ .Sc (by decide) (by decide)]
        exact h0 .Sc (by decide)
      · intro k
        rw [hfr₁ (K.un k) (by simp) (by simp)]
        exact h0 (K.un k) (by simp)
    obtain ⟨v₂, S₂, hedge, hZ₂, hO₂, hN₂⟩ :=
      edges_run es v₁ S₁ hX₁ hc₁
    have hZ₁ : S₁ .Z = [] := by
      rw [hfr₁ .Z (by decide) (by decide)]
      exact h0 .Z (by decide)
    have hZ₂' : S₂ .Z = (es.flatMap fun e =>
        delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))).reverse := by
      rw [hZ₂, hZ₁, List.append_nil]
    have hO₂' : S₂ .O = [] := by
      rw [hO₂, hfr₁ .O (by decide) (by decide)]
      exact h0 .O (by decide)
    have hN₂' : S₂ .N = cnt EmitSS.U n := by
      rw [hN₂, hN₁, Nat.zero_add]
    obtain ⟨v₃, S₃, hfin, hO₃⟩ := fin_run n _ v₂ S₂ hZ₂' hO₂' hN₂'
    have hred : reduceCsp x = bitEncode (cspOfGraph n es) := by
      simp [reduceCsp, hE]
    have hO₃' : S₃ .O = reduceCsp x := by
      rw [hO₃, hred, bitEncode_cspOfGraph]
    have hFlen : (es.flatMap fun e =>
        delimit (bitEncode (e.1, e.2, cspEdgeRel e.1 e.2))).length ≤
        (reduceCsp x).length := by
      rw [hred, bitEncode_cspOfGraph]
      simp only [List.length_append, List.length_cons]
      omega
    have hRlen := length_reduceCsp_le x
    refine ⟨v₃, S₃,
      RunLe.mono (((hrd.le le_rfl).trans hedge).trans (hfin.le le_rfl)) ?_,
      hO₃'⟩
    omega
  | none =>
    cases h₁ : readUnaryLength x with
    | none =>
      obtain ⟨v₁, S₁, hrd, hfr⟩ := rdN_none x h₁ v St hX
      have hbad := bad_run v₁ S₁
      have hO₁ : S₁ .O = [] := by
        rw [hfr .O (by decide) (by decide)]
        exact h0 .O (by decide)
      have hred0 : reduceCsp x = bitEncode noCsp := by
        simp [reduceCsp, hE]
      have hOfin : update S₁ .O ([true, false, false] ++ S₁ .O) .O =
          reduceCsp x := by
        rw [Function.update_self _ _ _, hO₁, List.append_nil, hred0,
          bitEncode_noCsp]
      refine ⟨v₁, update S₁ .O ([true, false, false] ++ S₁ .O),
        RunLe.mono ((hrd.le le_rfl).trans (hbad.le le_rfl)) ?_, hOfin⟩
      omega
    | some nv =>
      obtain ⟨n, r⟩ := nv
      have hmap : (decodeEs r).map (n, ·) = none := by
        have h := hE
        simp only [decodeE, h₁] at h
        exact h
      have hnone : decodeEs r = none := Option.map_eq_none_iff.mp hmap
      have hxEq : x = List.replicate n true ++ false :: r :=
        (readUnaryLength_eq_some_iff x n r).mp h₁
      have hxLen : x.length = n + 1 + r.length := by
        rw [hxEq]
        simp only [List.length_append, List.length_cons,
          List.length_replicate]
        omega
      have hN0 : St .N = cnt EmitSS.U 0 := by
        simp [h0 .N (by decide)]
      have hXrd : St .X =
          (List.replicate n true ++ false :: r).map Sym.bit := by
        rw [hX, hxEq]
      obtain ⟨v₁, S₁, hrd, hX₁, hN₁, hfr₁⟩ :=
        rdN_some n 0 v St r hXrd hN0
      have hc₁ : Clean S₁ := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hfr₁ .U (by decide) (by decide)]
          exact h0 .U (by decide)
        · rw [hfr₁ .V (by decide) (by decide)]
          exact h0 .V (by decide)
        · rw [hfr₁ .Hc (by decide) (by decide)]
          exact h0 .Hc (by decide)
        · rw [hfr₁ .Sc (by decide) (by decide)]
          exact h0 .Sc (by decide)
        · intro k
          rw [hfr₁ (K.un k) (by simp) (by simp)]
          exact h0 (K.un k) (by simp)
      obtain ⟨v₂, S₂, hbad2, hO₂⟩ := edges_bad r hnone v₁ S₁ hX₁ hc₁
      have hbad := bad_run v₂ S₂
      have hO₂' : S₂ .O = [] := by
        rw [hO₂, hfr₁ .O (by decide) (by decide)]
        exact h0 .O (by decide)
      have hred0 : reduceCsp x = bitEncode noCsp := by
        simp [reduceCsp, hE]
      have hOfin : update S₂ .O ([true, false, false] ++ S₂ .O) .O =
          reduceCsp x := by
        rw [Function.update_self _ _ _, hO₂', List.append_nil, hred0,
          bitEncode_noCsp]
      refine ⟨v₂, update S₂ .O ([true, false, false] ++ S₂ .O),
        RunLe.mono (((hrd.le le_rfl).trans hbad2).trans (hbad.le le_rfl))
          ?_,
        hOfin⟩
      omega

end Cslib.Complexity.Karp.EmitCsp

namespace Cslib.Complexity.Karp

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- **The 3-COLOR to BINARY CSP machine as a host component.** The multi-stack Turing machine
that computes the 3-COLOR to BINARY CONSTRAINT SATISFACTION reduction on bit strings, packaged as
a host component: its twenty-three stacks (the output stack, the accumulator and the copy of the
conversion's output stack hold booleans, every other stack holds symbols of the SAT verifier
alphabet), its labels and its program are those of the machine, and the list of its stacks names
each of the twenty-three stacks exactly once. -/
abbrev emitCspComp : Host.Comp where
  K := EmitCsp.K
  Γ := EmitCsp.Γ
  finΓ k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try infer_instance
    cases k <;> infer_instance
  L := EmitCsp.Lab
  prog := EmitCsp.prog
  ks := [.X, .O, .N, .U, .V, .Hc, .Sc, .Z, .un .X, .un .O, .un .A, .un .H, .un .N, .un .M,
    .un .C, .un .S1, .un .S2, .un .Y, .un .Z, .un .T, .un .L, .un .R, .un .Rt]
  ks_nodup := by decide
  mem_ks k := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> try decide
    cases k <;> decide

/-- **3-COLOR ≤ BINARY CONSTRAINT SATISFACTION is polynomial-time.** The map on bit strings that
sends the graph encoding of a number $n$ and a list $es$ of pairs of natural numbers to the
canonical bitstring encoding of the binary CSP of $n$ and $es$ (one variable with domain
$[0, 1, 2]$ per vertex and one constraint per pair), and every other bit string to the canonical
bitstring encoding of the infeasible instance, is computable in polynomial time. -/
theorem isPolyTime_reduceCsp : IsPolyTime reduceCsp := by
  have hdone : emitCspComp.prog EmitCsp.Lab.done = .halt := rfl
  refine Host.isPolyTime_reduction (c := emitCspComp)
    (cX := EmitCsp.K.X) (cO := EmitCsp.K.O)
    (gX := SatVerifier.Sym.bit) (start := EmitCsp.start)
    (done := EmitCsp.Lab.done) (eO := Equiv.refl _)
    (f := reduceCsp)
    (p := Polynomial.C 1000 * (Polynomial.X + 1)) hdone
    fun x => ?_
  obtain ⟨v', S', hrun, hO⟩ :=
    EmitCsp.run x false
      (Function.update (fun _ => []) EmitCsp.K.X
        (x.map SatVerifier.Sym.bit))
      (by simp) (fun k hk => Function.update_of_ne hk _ _)
  refine ⟨v', S', ?_, ?_⟩
  · have heval :
        (Polynomial.C 1000 * (Polynomial.X + 1)).eval x.length =
          1000 * (x.length + 1) := by simp
    rw [heval]
    exact hrun
  · simpa using hO

/-- **3-COLOR reduces to BINARY CONSTRAINT SATISFACTION.** There is a polynomial-time computable
map $f$ on bit strings such that, for every bit string $x$, 3-COLOR accepts $x$ exactly when
BINARY CONSTRAINT SATISFACTION accepts $f(x)$. -/
theorem col3Dec_polyManyOneRed_binaryCspDec : PolyManyOneRed col3Dec binaryCspDec := by
  exact ⟨reduceCsp, isPolyTime_reduceCsp,
    col3Dec_eq_binaryCspDec_reduceCsp⟩

end Cslib.Complexity.Karp
