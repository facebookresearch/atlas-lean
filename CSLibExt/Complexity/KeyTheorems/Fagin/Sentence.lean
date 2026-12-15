/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Arith
public import CSLibExt.Complexity.KeyTheorems.Fagin.Iso

/-!
# The tableau sentence

For the hard half of Fagin's theorem, an existential second-order sentence describes an
accepting computation of an NP verifier on the canonical encoding of the graph, with respect to
an existentially quantified linear order of the vertices. This file builds that sentence from
numeric data of the machine (`Sentence.Data`: the situation tables of its Cook–Levin encoding and
a few symbol codes), independently of the machine itself.

Time steps are lists of `k₁` vertices and stack depths lists of `k₂` vertices, read as base-`n`
numbers (`Arith.tval`). Relation symbols: `0` the edges, `1` the order, `2` addition and `3`
multiplication on `k₂`-digit numbers, `4` the binary expansions of `1, …, n`, then one symbol
per (label, state) code (`labS`) and one per stack and symbol code (`cellS`).

## Main declarations

* `Sentence.Data`, `Sentence.tableau`: the data and the sentence.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

namespace Sentence

open NFO Arith

/-- **Numeric data of a machine tableau.** The sizes and situation tables of a Cook–Levin encoding
of a machine: the number $A_0$ of label/state codes, the number $K$ of stacks, the symbol-code bound
$g$, the number $N$ of situations, the window depth $d$, and the tables of situation labels,
windows, next labels, pushed lengths, consumed lengths and pushed symbols; the numbers of the input
and output stacks; the initial and accepting label/state codes; the codes of the accept symbol, of
the bits of the graph encoding, of the separator and of the certificate bits; the coefficients of
the certificate bound, lowest degree first; and the digit counts $k_1$, $k_2$ of time steps and
stack depths. -/
structure Data where
  A0 : ℕ
  KK : ℕ
  g : ℕ
  N : ℕ
  d : ℕ
  la : ℕ → ℕ
  wa : ℕ → ℕ → ℕ → ℕ
  na : ℕ → ℕ
  pl : ℕ → ℕ → ℕ
  cn : ℕ → ℕ → ℕ
  pu : ℕ → ℕ → ℕ → ℕ
  sIn : ℕ
  sOut : ℕ
  uInit : ℕ
  uAcc : ℕ
  cAcc : ℕ
  cBit : Bool → ℕ
  cSep : ℕ
  cY : Bool → ℕ
  coeffs : List ℕ
  k1 : ℕ
  k2 : ℕ

/-! ### Relation symbols -/

-- The order.
def ltS : ℕ := 1
-- Addition on stack depths.
def addS : ℕ := 2
-- Multiplication on stack depths.
def mulS : ℕ := 3
-- Binary expansions of `1, …, n`.
def cntS : ℕ := 4
-- Label/state code `u` at a time step.
def labS (u : ℕ) : ℕ := 5 + u
namespace Data

variable (D : Data)

-- Symbol code `c` on stack `s` at a time step and depth.
def cellS (s c : ℕ) : ℕ := 5 + D.A0 + s * D.g + c
-- Number of existentially quantified relations.
def numRel : ℕ := 4 + D.A0 + D.KK * D.g

/-! ### Variable names -/

-- The names `b, b + 1, …, b + m - 1`.
def blk (b m : ℕ) : List ℕ := (List.range m).map (b + ·)

-- A time step.
def τ : List ℕ := blk 0 D.k1
-- The next time step.
def τ' : List ℕ := blk D.k1 D.k1
-- The `j`-th block of names for a stack depth.
def nb (j : ℕ) : List ℕ := blk (2 * D.k1 + j * D.k2) D.k2
-- First name of the vertex variables.
def vb : ℕ := 2 * D.k1 + 16 * D.k2
-- A vertex variable `j < 8`.
def vv (j : ℕ) : ℕ := D.vb + j
-- Fresh base for the formula helpers.
def fr : ℕ := D.vb + 8

-- A stack depth (block `nb 0`). Blocks `nb 7` to `nb 15` are temporaries.
abbrev ι : List ℕ := D.nb 0
-- The next stack depth (block `nb 1`).
abbrev ι' : List ℕ := D.nb 1
-- A shifted depth in the row update (block `nb 2`).
abbrev μ : List ℕ := D.nb 2
-- The old depth read by the row update (block `nb 3`).
abbrev ι₀ : List ℕ := D.nb 3
-- The constant `X`, the length of the graph encoding (block `nb 4`).
abbrev X : List ℕ := D.nb 4
-- The constant `Q`, the last allowed certificate position (block `nb 5`).
abbrev Q : List ℕ := D.nb 5
-- The constant `Bs`, the position where the edge table starts (block `nb 6`).
abbrev Bs : List ℕ := D.nb 6

-- The vertex `top`, the top bit of `n`.
abbrev vtop : ℕ := D.vv 0
-- The vertex `last`, the greatest vertex.
abbrev vlast : ℕ := D.vv 1
-- A vertex `i`, a bit position of `n`.
abbrev vi : ℕ := D.vv 2
-- A vertex `a`, the source of an edge.
abbrev va : ℕ := D.vv 3
-- A vertex `b`, the target of an edge.
abbrev vbb : ℕ := D.vv 4

/-! ### Building blocks -/

/-- **Addition atom.** For tuples of variables $\bar x$, $\bar y$, $\bar z$, the atomic formula
applying the addition symbol to their concatenation. -/
def add3 (xs ys zs : List ℕ) : NFO := .rel addS (xs ++ ys ++ zs)
/-- **Multiplication atom.** For tuples of variables $\bar x$, $\bar y$, $\bar z$, the atomic
formula applying the multiplication symbol to their concatenation. -/
def mul3 (xs ys zs : List ℕ) : NFO := .rel mulS (xs ++ ys ++ zs)

/-- **Exactly one relation holds.** For relation symbols $f(0), \dots, f(A - 1)$ and a tuple of
variables $\bar x$, the formula saying that $f(u)$ holds of $\bar x$ for some $u < A$ and that
$f(u)$ and $f(u')$ do not both hold of $\bar x$ for $u < u' < A$. -/
def exactlyOne (f : ℕ → ℕ) (A : ℕ) (xs : List ℕ) : NFO :=
  .and (disj ((List.range A).map fun u => .rel (f u) xs))
    (conj ((List.range A).flatMap fun u => ((List.range A).filter (u < ·)).map fun u' =>
      .not (.and (.rel (f u) xs) (.rel (f u') xs))))

/-- **Cell atom.** For a stack number $s$, a symbol code $c$ and tuples of variables $\bar t$ (a
time step) and $\bar j$ (a depth), the atomic formula applying the cell relation symbol of $(s, c)$
to the concatenation of $\bar t$ and $\bar j$. -/
def cellAt (s c : ℕ) (t j : List ℕ) : NFO := .rel (D.cellS s c) (t ++ j)

/-- **Order or equality of vertices.** For variables $x$, $y$, the formula $x = y \lor x < y$ with
the order symbol. -/
def leV (x y : ℕ) : NFO := .or (.eq x y) (.rel ltS [x, y])

/-- **Horner's rule as a formula.** For coefficients $c_0, \dots, c_r$ (lowest degree first), tuples
of variables $\bar x$ and $\bar o$ and a base $f$ for its bound variables, the formula defined by
recursion on the coefficients: for no coefficients, $\bar o$ is the zero tuple; for $c_0$ followed
by $c'$, there are tuples $\bar z$, $\bar w$, $\bar c$ such that $\bar z$ is the Horner value of
$c'$ at $\bar x$, the multiplication symbol relates $\bar z$, $\bar x$, $\bar w$, $\bar c$ is the
constant tuple $c_0$, and the addition symbol relates $\bar w$, $\bar c$, $\bar o$. -/
def horner (k2 : ℕ) (xs out : List ℕ) : List ℕ → ℕ → NFO
  | [], f => tZero ltS out f
  | c :: cs, f =>
      let z := blk f k2
      let w := blk (f + k2) k2
      let cc := blk (f + 2 * k2) k2
      exs z (exs w (exs cc (conj [horner k2 xs z cs (f + 3 * k2), mul3 z xs w,
        tConst ltS c cc (f + 3 * k2), add3 w cc out])))

/-! ### The constraints -/

/-- **Functionality of the tableau relations.** The sentence saying that every time step has exactly
one label/state code and that, at every time step and depth, every stack has exactly one symbol
code. -/
def functional : NFO :=
  .and (alls D.τ (exactlyOne labS D.A0 D.τ))
    (alls D.τ (alls D.ι (conj ((List.range D.KK).map fun s =>
      exactlyOne (D.cellS s) D.g (D.τ ++ D.ι)))))

/-- **The top bit of the number of vertices.** For the greatest vertex $\ell$ and a vertex $\tau$,
the formula saying that bit $\tau$ of $\ell + 1$ is set and that no higher bit of $\ell + 1$ is set,
with bits read off the binary counting symbol. -/
def topBit : NFO :=
  .and (.rel cntS [D.vlast, D.vtop])
    (all D.vi (imp (.rel ltS [D.vtop, D.vi]) (.not (.rel cntS [D.vlast, D.vi]))))

/-- **Start of the edge table.** The formula saying that the start of the edge table is $2\tau + 3$
for the top bit $\tau$ of the number of vertices, the position just after the encoding of that
number. -/
def baseDef : NFO :=
  exs (D.nb 7) (exs (D.nb 8) (conj [tEmb ltS (D.nb 7) D.vtop D.fr, add3 (D.nb 7) (D.nb 7) (D.nb 8),
    tAddConst ltS 3 (D.nb 8) D.Bs D.fr]))

/-- **Length of the graph encoding.** The formula saying that the length constant is the start of
the edge table plus $3 n^2$. -/
def xDef : NFO :=
  exs (D.nb 7) (exs (D.nb 8) (exs (D.nb 9) (conj [tPow ltS 2 (D.nb 7) D.fr,
    add3 (D.nb 7) (D.nb 7) (D.nb 8), add3 (D.nb 8) (D.nb 7) (D.nb 9), add3 D.Bs (D.nb 9) D.X])))

/-- **Last certificate position.** The formula saying that the last allowed certificate position is
$X + p(X)$, for the length $X$ of the graph encoding and the certificate bound $p$ evaluated by
Horner's rule. -/
def qDef : NFO :=
  exs (D.nb 7) (.and (horner D.k2 D.X (D.nb 7) D.coeffs D.fr) (add3 D.X (D.nb 7) D.Q))

/-- **Input cell.** For a symbol code $c$, the cell atom of the input stack and code $c$ at the
current time step and depth. -/
def inCell (c : ℕ) : NFO := D.cellAt D.sIn c D.τ D.ι

/-- **Encoding of the number of vertices.** The formula saying that, on the input stack at the
current time step, depth $2i$ holds the code of the bit one and depth $2i + 1$ holds the code of bit
$i$ of the number of vertices, for every $i$ up to the top bit. -/
def natPart : NFO :=
  all D.vi (imp (leV D.vi D.vtop) (alls D.ι (conj [
    imp (exs (D.nb 7) (.and (tEmb ltS (D.nb 7) D.vi D.fr) (add3 (D.nb 7) (D.nb 7) D.ι)))
      (D.inCell (D.cBit true)),
    imp (exs (D.nb 7) (exs (D.nb 8) (conj [tEmb ltS (D.nb 7) D.vi D.fr,
        add3 (D.nb 7) (D.nb 7) (D.nb 8), tAddConst ltS 1 (D.nb 8) D.ι D.fr])))
      (.and (imp (.rel cntS [D.vlast, D.vi]) (D.inCell (D.cBit true)))
        (imp (.not (.rel cntS [D.vlast, D.vi])) (D.inCell (D.cBit false))))])))

/-- **Position of an edge-table block.** For a number $r$, the formula saying that the current depth
is $B + 3(a n + b) + r$, for the start $B$ of the edge table and the vertices $a$, $b$. -/
def blockPos (r : ℕ) : NFO :=
  exs (D.nb 7) (exs (D.nb 8) (exs (D.nb 9) (exs (D.nb 10) (conj [
    tEmb2 ltS (D.nb 7) D.va D.vbb D.fr, add3 (D.nb 7) (D.nb 7) (D.nb 8),
    add3 (D.nb 8) (D.nb 7) (D.nb 9), add3 D.Bs (D.nb 9) (D.nb 10),
    tAddConst ltS r (D.nb 10) D.ι D.fr]))))

/-- **Encoding of the edge table.** The formula saying that, on the input stack at the current time
step, the depths $B + 3(a n + b)$, $B + 3(a n + b) + 1$ and $B + 3(a n + b) + 2$ hold the codes of
the bit one, of the edge bit from $a$ to $b$, and of the bit zero, for all vertices $a$, $b$, where
$B$ is the start of the edge table. -/
def tablePart : NFO :=
  all D.va (all D.vbb (alls D.ι (conj [
    imp (D.blockPos 0) (D.inCell (D.cBit true)),
    imp (D.blockPos 1) (.and (imp (.rel 0 [D.va, D.vbb]) (D.inCell (D.cBit true)))
      (imp (.not (.rel 0 [D.va, D.vbb])) (D.inCell (D.cBit false)))),
    imp (D.blockPos 2) (D.inCell (D.cBit false))])))

/-- **The first row.** The formula saying that at time step zero the label/state code is the initial
one, every stack other than the input stack is empty, and the input stack holds the encoding of the
number of vertices, the bit zero ending it, the encoding of the edge table, the separator at depth
$X$, codes of certificate bits or the empty code after $X$ with no empty cell before a nonempty one,
and empty cells after depth $Q$. -/
def initRow : NFO :=
  alls D.τ (imp (tZero ltS D.τ D.fr) (conj [
    .rel (labS D.uInit) D.τ,
    alls D.ι (conj (((List.range D.KK).filter (· ≠ D.sIn)).map fun s => D.cellAt s 0 D.τ D.ι)),
    D.natPart,
    alls D.ι (imp (tAddConst ltS 1 D.ι D.Bs D.fr) (D.inCell (D.cBit false))),
    D.tablePart,
    alls D.ι (imp (tEqL D.ι D.X) (D.inCell D.cSep)),
    alls D.ι (imp (tLt ltS D.X D.ι D.fr)
      (disj [D.inCell 0, D.inCell (D.cY false), D.inCell (D.cY true)])),
    alls D.ι (alls D.ι' (imp (.and (tSucc ltS D.ι D.ι' D.fr) (tLt ltS D.X D.ι D.fr))
      (imp (D.inCell 0) (D.cellAt D.sIn 0 D.τ D.ι')))),
    alls D.ι (imp (tLt ltS D.Q D.ι D.fr) (D.inCell 0))]))

/-- **A situation holds.** For a situation $i$, the formula saying that at the current time step the
label/state code is that of $i$ and, for every stack and every depth below the window depth, the
cell holds the window code of $i$. -/
def sitHolds (i : ℕ) : NFO :=
  .and (.rel (labS (D.la i)) D.τ)
    (conj ((List.range D.KK).flatMap fun s => (List.range D.d).map fun r =>
      alls D.ι (imp (tConst ltS r D.ι D.fr) (D.cellAt s (D.wa i s r) D.τ D.ι))))

/-- **Row update of a stack.** For a situation $i$ and a stack $s$, the formula saying that, at the
current depth of the next time step, stack $s$ holds the symbols pushed by $i$ at depths below their
number, the cell of the current time step shifted by the numbers of pushed and consumed symbols
where that cell exists, and the empty code past the shifted row. -/
def upd (i s : ℕ) : NFO :=
  conj [
    conj ((List.range (D.pl i s)).map fun r =>
      imp (tConst ltS r D.ι D.fr) (D.cellAt s (D.pu i s r) D.τ' D.ι)),
    alls D.μ (alls D.ι₀ (imp (.and (tAddConst ltS (D.pl i s) D.μ D.ι D.fr)
        (tAddConst ltS (D.cn i s) D.μ D.ι₀ D.fr))
      (conj ((List.range D.g).map fun c => imp (D.cellAt s c D.τ D.ι₀) (D.cellAt s c D.τ' D.ι))))),
    imp (.and (exs D.μ (tAddConst ltS (D.pl i s) D.μ D.ι D.fr))
        (.not (exs D.μ (exs D.ι₀ (.and (tAddConst ltS (D.pl i s) D.μ D.ι D.fr)
          (tAddConst ltS (D.cn i s) D.μ D.ι₀ D.fr))))))
      (D.cellAt s 0 D.τ' D.ι)]

/-- **The row after a situation.** For a situation $i$, the formula saying that at the next time
step the label/state code is the next one of $i$ and every stack is updated by $i$ at every depth.
-/
def sitNext (i : ℕ) : NFO :=
  .and (.rel (labS (D.na i)) D.τ')
    (conj ((List.range D.KK).map fun s => alls D.ι (D.upd i s)))

/-- **Steps of the tableau.** The sentence saying that, for every time step and its successor, every
situation that holds at the time step determines the row at its successor. -/
def stepRows : NFO :=
  alls D.τ (alls D.τ' (imp (tSucc ltS D.τ D.τ' D.fr)
    (conj ((List.range D.N).map fun i => imp (D.sitHolds i) (D.sitNext i)))))

/-- **Acceptance in the last row.** The sentence saying that at the last time step the label/state
code is the accepting one and the top cell of the output stack holds the code of the accept symbol.
-/
def accRow : NFO :=
  alls D.τ (imp (tMax ltS D.τ D.fr) (.and (.rel (labS D.uAcc) D.τ)
    (alls D.ι (imp (tZero ltS D.ι D.fr) (D.cellAt D.sOut D.cAcc D.τ D.ι)))))

/-- **The first row with its constants.** The sentence saying that there are vertices $\ell$ and
$\tau$ and tuples $B$, $X$, $Q$ such that $\ell$ is the greatest vertex, $\tau$ is the top bit of
$\ell + 1$, $B$ is the start of the edge table, $X$ the length of the graph encoding, $Q$ the last
certificate position, and the first row holds. -/
def constPart : NFO :=
  exs [D.vlast, D.vtop] (exs D.Bs (exs D.X (exs D.Q (conj [isLast ltS D.vlast D.fr, D.topBit,
    D.baseDef, D.xDef, D.qDef, D.initRow]))))

/-- **The tableau sentence.** For tableau data $D$, the conjunction of the strict total order
axioms, the axioms for addition and multiplication on $k_2$-digit numbers, the axioms for binary
counting, the functionality of the tableau relations, the steps of the tableau, acceptance in the
last row, and the first row with its constants. -/
def tableau : NFO :=
  conj [orderAx ltS, addAx ltS addS D.k2, mulAx ltS addS mulS D.k2, cntAx ltS cntS,
    D.functional, D.stepRows, D.accRow, D.constPart]

end Data

end Sentence

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
