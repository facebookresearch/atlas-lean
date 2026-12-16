/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Syntax
public import Mathlib.Data.Nat.Log
public import Mathlib.ModelTheory.Order

/-!
# Buss's bounded arithmetic theories `S^i_2` and `T^i_2`

Buss's language `L` (`BussLanguage`) has the function symbols `0`, `S`, `+`, `·`, `|x|`,
`⌊x/2⌋`, `#` and the relation symbol `≤`, besides Mathlib's built-in equality. Its standard
model is `ℕ` (`instNat`), with `|x| = ⌈log₂(x + 1)⌉` and `x # y = 2 ^ (|x| · |y|)`. This
module defines

* the bounded quantifiers `(∀x ≤ t) φ` and `(∃x ≤ t) φ` (`boundedAll`, `boundedEx`), sharply
  bounded when `t` has the form `|s|`;
* the class `Σ^b_0 = Π^b_0` of formulas all of whose quantifiers are sharply bounded
  (`IsSharplyBounded`) and the classes `Σ^b_i`, `Π^b_i` (`IsSigmaB`, `IsPiB`), by Buss's
  inductive clauses, which on a formula in prenex form count the alternations of bounded
  quantifiers and ignore the sharply bounded ones; a formula that is not in prenex form is
  classified through its connectives;
* Buss's 32 open axioms `BASIC`;
* the induction axioms `indAxiom`, `pindAxiom`, `lindAxiom` and the schemes `IND`, `PIND`,
  `LIND` for a class of formulas;
* the theories `S2i i` (`S^i_2`), `T2i i` (`T^i_2`), `S2` (`S_2`) and `T2` (`T_2`).

Bound variables are Mathlib's de Bruijn levels: a quantifier in front of
`φ : BussLanguage.BoundedFormula α (n + 1)` binds the last bound variable `&n`. An induction
body `φ : BussLanguage.BoundedFormula (Fin k) 1` has the induction variable `x = &0` and `k`
parameters as free variables; its induction axiom is universally closed over the parameters.

The survey of Beyersdorff, Pudlák's papers and Buss's lecture notes cited below name `BASIC`
without listing it, and describe the classes `Σ^b_i` by counting quantifier alternations in
prenex form; the list of axioms and the inductive clauses used here are those of Buss's book
*Bounded Arithmetic* (1986), Sections 2.1 and 2.2.

## References

* Olaf Beyersdorff, "On the correspondence between arithmetic theories and propositional proof
  systems – a survey", *Mathematical Logic Quarterly* 55(2):116–137, 2009,
  doi:10.1002/malq.200710069 (Section 5; numbering of the author's pre-review version
  deposited at White Rose Research Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>).
* Pavel Pudlák, "Some relations between subsystems of arithmetic and complexity of
  computations", in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications
  21, Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2).
* Pavel Pudlák, "Incompleteness in the finite domain", *Bulletin of Symbolic Logic*
  23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Sections 2.2 and 2.3).
* Samuel R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of
  Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
  <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2).
* Samuel R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, author's copy
  <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/> (Section 2.1, pp. 29–30: the classes
  `Σ^b_i` and `Π^b_i`; Section 2.2, pp. 30–31: the axioms of `BASIC`).
-/

@[expose] public section

universe u

namespace Cslib.Logic.FOL.BoundedArithmetic

open FirstOrder FirstOrder.Language

/-! ### The language `L` and its standard model -/

/-- **Function symbols of Buss's language $L$.** For each $n$, the $n$-ary function symbols of
$L$: the constant $0$; the unary symbols $S$ (successor), $|x|$ (length) and
$\lfloor x/2\rfloor$ (halving); and the binary symbols $+$, $\cdot$ and $\#$ (smash).

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the language $L$; numbering of the author's pre-review
version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
inductive BussFunctions : ℕ → Type
  /-- The constant `0`. -/
  | zero : BussFunctions 0
  /-- The successor `S`. -/
  | succ : BussFunctions 1
  /-- The length `|x|`. -/
  | length : BussFunctions 1
  /-- The halving `⌊x/2⌋`. -/
  | half : BussFunctions 1
  /-- Addition `+`. -/
  | add : BussFunctions 2
  /-- Multiplication `·`. -/
  | mul : BussFunctions 2
  /-- The smash function `#`. -/
  | smash : BussFunctions 2

/-- **Relation symbols of Buss's language $L$.** For each $n$, the $n$-ary relation symbols of
$L$ other than equality: the only one is the binary symbol $\le$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the language $L$; numbering of the author's pre-review
version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
inductive BussRelations : ℕ → Type
  /-- The order `≤`. -/
  | le : BussRelations 2

/-- **Buss's language $L$ of bounded arithmetic.** The first-order language with the function
symbols $0$, $S$, $|x|$, $\lfloor x/2\rfloor$, $+$, $\cdot$ and $\#$ and the relation symbol
$\le$, besides equality.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the language $L$; numbering of the author's pre-review
version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
def BussLanguage : FirstOrder.Language where
  Functions := BussFunctions
  Relations := BussRelations

-- `≤` is the order symbol of `L`, so that `Term.le s t` is the atomic formula `s ≤ t`.
instance instIsOrdered : BussLanguage.IsOrdered where
  leSymb := BussRelations.le

/-- **The standard model of $L$.** The structure on $\mathbb N$ that interprets $0$, $S$, $+$,
$\cdot$ and $\le$ as usual, $\lfloor x/2\rfloor$ as the integer half of $x$, $|x|$ as
$\lceil\log_2(x+1)\rceil$, the length of the binary representation of $x$, and $x\#y$ as
$2^{|x|\cdot|y|}$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the language $L$; numbering of the author's pre-review
version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
instance instNat : BussLanguage.Structure ℕ where
  funMap f ts := match f with
    | .zero => 0
    | .succ => ts 0 + 1
    | .length => Nat.clog 2 (ts 0 + 1)
    | .half => ts 0 / 2
    | .add => ts 0 + ts 1
    | .mul => ts 0 * ts 1
    | .smash => 2 ^ (Nat.clog 2 (ts 0 + 1) * Nat.clog 2 (ts 1 + 1))
  RelMap R ts := match R with
    | .le => ts 0 ≤ ts 1

-- In the standard model, the symbol `≤` of `L` is the order of `ℕ`.
instance instOrderedStructureNat : BussLanguage.OrderedStructure ℕ where
  relMap_leSymb _ := Iff.rfl

/-! ### Terms -/

/-- **The term $0$.** The constant $0$ of $L$, as a term with variables in any type.

Source: derived here. -/
def tZero {β : Type*} : BussLanguage.Term β :=
  Term.func BussFunctions.zero ![]

/-- **The term $St$.** The successor symbol $S$ applied to a term $t$.

Source: derived here. -/
def tSucc {β : Type*} (t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.succ ![t]

/-- **The term $|t|$.** The length symbol $|x|$ applied to a term $t$.

Source: derived here. -/
def tLength {β : Type*} (t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.length ![t]

/-- **The term $\lfloor t/2\rfloor$.** The halving symbol $\lfloor x/2\rfloor$ applied to a term
$t$.

Source: derived here. -/
def tHalf {β : Type*} (t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.half ![t]

/-- **The term $s+t$.** The addition symbol $+$ applied to terms $s$ and $t$.

Source: derived here. -/
def tAdd {β : Type*} (s t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.add ![s, t]

/-- **The term $s\cdot t$.** The multiplication symbol $\cdot$ applied to terms $s$ and $t$.

Source: derived here. -/
def tMul {β : Type*} (s t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.mul ![s, t]

/-- **The term $s\#t$.** The smash symbol $\#$ applied to terms $s$ and $t$.

Source: derived here. -/
def tSmash {β : Type*} (s t : BussLanguage.Term β) : BussLanguage.Term β :=
  Term.func BussFunctions.smash ![s, t]

section Realize

variable {β : Type*} (v : β → ℕ) (s t : BussLanguage.Term β)

@[simp] theorem realize_tZero : (tZero : BussLanguage.Term β).realize v = 0 := rfl

@[simp] theorem realize_tSucc : (tSucc t).realize v = t.realize v + 1 := rfl

@[simp] theorem realize_tLength : (tLength t).realize v = Nat.clog 2 (t.realize v + 1) := rfl

@[simp] theorem realize_tHalf : (tHalf t).realize v = t.realize v / 2 := rfl

@[simp] theorem realize_tAdd : (tAdd s t).realize v = s.realize v + t.realize v := rfl

@[simp] theorem realize_tMul : (tMul s t).realize v = s.realize v * t.realize v := rfl

@[simp] theorem realize_tSmash :
    (tSmash s t).realize v =
      2 ^ (Nat.clog 2 (s.realize v + 1) * Nat.clog 2 (t.realize v + 1)) := rfl

end Realize

/-! ### Bounded quantifiers and the classes `Σ^b_i`, `Π^b_i` -/

/-- **Bounded universal quantifier.** For a term $t$ and a formula $\varphi$ with one more bound
variable $x$, the formula $(\forall x\le t)\,\varphi$, that is $\forall x\,(x\le t\to\varphi)$,
where $t$ does not contain $x$: when the variables $x_0,\dots,x_{n-1}$ of enclosing
quantifiers are in scope and $x$ is the new variable $x_n$, the term $t$ uses, besides free
variables, only $x_0,\dots,x_{n-1}$, and keeps its meaning inside the quantifier. The
quantifier is sharply bounded when $t$ has the form $|s|$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: bounded and sharply bounded quantifiers; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
def boundedAll {α : Type*} {n : ℕ} (t : BussLanguage.Term (α ⊕ Fin n))
    (φ : BussLanguage.BoundedFormula α (n + 1)) : BussLanguage.BoundedFormula α n :=
  (Term.le (&(Fin.last n)) (t.relabel (Sum.map id Fin.castSucc)) ⟹ φ).all

/-- **Bounded existential quantifier.** For a term $t$ and a formula $\varphi$ with one more
bound variable $x$, the formula $(\exists x\le t)\,\varphi$, that is
$\exists x\,(x\le t\wedge\varphi)$, where $t$ does not contain $x$: when the variables
$x_0,\dots,x_{n-1}$ of enclosing quantifiers are in scope and $x$ is the new variable $x_n$, the
term $t$ uses, besides free variables, only $x_0,\dots,x_{n-1}$, and keeps its meaning inside
the quantifier. The quantifier is sharply bounded when $t$ has the form $|s|$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: bounded and sharply bounded quantifiers; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>). -/
def boundedEx {α : Type*} {n : ℕ} (t : BussLanguage.Term (α ⊕ Fin n))
    (φ : BussLanguage.BoundedFormula α (n + 1)) : BussLanguage.BoundedFormula α n :=
  (Term.le (&(Fin.last n)) (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ).ex

/-- **The class $\Sigma^b_0=\Pi^b_0$ of sharply bounded formulas.** The formulas of $L$ all of
whose quantifiers are sharply bounded: the smallest class of formulas that contains the
quantifier-free formulas, contains $\varphi\to\psi$ whenever it contains $\varphi$ and $\psi$,
and contains $(\forall x\le|s|)\,\varphi$ and $(\exists x\le|s|)\,\varphi$ whenever it contains
$\varphi$, for every term $s$ not containing $x$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: bounded and sharply bounded quantifiers, $\Sigma^b_i$
and $\Pi^b_i$; numbering of the author's pre-review version deposited at White Rose Research
Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>); Pavel Pudlák, *Incompleteness in
the finite domain*, *Bulletin of Symbolic Logic* 23(4):405–441, 2017, doi:10.1017/bsl.2017.32,
arXiv:1601.01487v2 (Section 2.3: the classes $\Sigma^b_n$, $\Pi^b_n$). -/
inductive IsSharplyBounded {α : Type u} : {n : ℕ} → BussLanguage.BoundedFormula α n → Prop
  | of_isQF {n : ℕ} {φ : BussLanguage.BoundedFormula α n} (h : φ.IsQF) : IsSharplyBounded φ
  | imp {n : ℕ} {φ ψ : BussLanguage.BoundedFormula α n} (h₁ : IsSharplyBounded φ)
      (h₂ : IsSharplyBounded ψ) : IsSharplyBounded (φ ⟹ ψ)
  | sharpAll {n : ℕ} (s : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsSharplyBounded φ) :
      IsSharplyBounded (boundedAll (tLength s) φ)
  | sharpEx {n : ℕ} (s : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsSharplyBounded φ) :
      IsSharplyBounded (boundedEx (tLength s) φ)

mutual

/-- **The classes $\Sigma^b_i$ of bounded formulas.** Defined together with the classes
$\Pi^b_i$ by Buss's inductive clauses: $\Sigma^b_0$ is the class of formulas all of whose
quantifiers are sharply bounded, and $\Sigma^b_{i+1}$ is the smallest
class of formulas that contains $\Pi^b_i$, contains $(\exists x\le t)\,\varphi$ and
$(\forall x\le|s|)\,\varphi$ whenever it contains $\varphi$ (for terms $t$ and $s$ not containing
$x$), and contains $\varphi\to\psi$ whenever $\varphi$ is in $\Pi^b_{i+1}$ and $\psi$ is in
$\Sigma^b_{i+1}$. On a formula in prenex form, these clauses count the alternations of bounded
quantifiers, ignoring sharply bounded quantifiers; a formula not in prenex form is classified
through its connectives.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: bounded and sharply bounded quantifiers, $\Sigma^b_i$
and $\Pi^b_i$; numbering of the author's pre-review version deposited at White Rose Research
Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>); Pavel Pudlák, *Incompleteness in
the finite domain*, *Bulletin of Symbolic Logic* 23(4):405–441, 2017, doi:10.1017/bsl.2017.32,
arXiv:1601.01487v2 (Section 2.3: the classes $\Sigma^b_n$, $\Pi^b_n$). The inductive clauses
are those of Samuel R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/> (Section 2.1, pp. 29–30). -/
inductive IsSigmaB {α : Type u} : ℕ → {n : ℕ} → BussLanguage.BoundedFormula α n → Prop
  | of_isSharplyBounded {n : ℕ} {φ : BussLanguage.BoundedFormula α n}
      (h : IsSharplyBounded φ) : IsSigmaB 0 φ
  | of_isPiB {i n : ℕ} {φ : BussLanguage.BoundedFormula α n} (h : IsPiB i φ) :
      IsSigmaB (i + 1) φ
  | ex {i n : ℕ} (t : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsSigmaB (i + 1) φ) :
      IsSigmaB (i + 1) (boundedEx t φ)
  | sharpAll {i n : ℕ} (s : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsSigmaB (i + 1) φ) :
      IsSigmaB (i + 1) (boundedAll (tLength s) φ)
  | imp {i n : ℕ} {φ ψ : BussLanguage.BoundedFormula α n} (h₁ : IsPiB (i + 1) φ)
      (h₂ : IsSigmaB (i + 1) ψ) : IsSigmaB (i + 1) (φ ⟹ ψ)

/-- **The classes $\Pi^b_i$ of bounded formulas.** Defined together with the classes
$\Sigma^b_i$ by Buss's inductive clauses: $\Pi^b_0$ is the class of formulas all of whose
quantifiers are sharply bounded, and $\Pi^b_{i+1}$ is the smallest
class of formulas that contains $\Sigma^b_i$, contains $(\forall x\le t)\,\varphi$ and
$(\exists x\le|s|)\,\varphi$ whenever it contains $\varphi$ (for terms $t$ and $s$ not containing
$x$), and contains $\varphi\to\psi$ whenever $\varphi$ is in $\Sigma^b_{i+1}$ and $\psi$ is in
$\Pi^b_{i+1}$. On a formula in prenex form, these clauses count the alternations of bounded
quantifiers, ignoring sharply bounded quantifiers; a formula not in prenex form is classified
through its connectives.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: bounded and sharply bounded quantifiers, $\Sigma^b_i$
and $\Pi^b_i$; numbering of the author's pre-review version deposited at White Rose Research
Online, <https://eprints.whiterose.ac.uk/id/eprint/74440/>); Pavel Pudlák, *Incompleteness in
the finite domain*, *Bulletin of Symbolic Logic* 23(4):405–441, 2017, doi:10.1017/bsl.2017.32,
arXiv:1601.01487v2 (Section 2.3: the classes $\Sigma^b_n$, $\Pi^b_n$). The inductive clauses
are those of Samuel R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/> (Section 2.1, pp. 29–30). -/
inductive IsPiB {α : Type u} : ℕ → {n : ℕ} → BussLanguage.BoundedFormula α n → Prop
  | of_isSharplyBounded {n : ℕ} {φ : BussLanguage.BoundedFormula α n}
      (h : IsSharplyBounded φ) : IsPiB 0 φ
  | of_isSigmaB {i n : ℕ} {φ : BussLanguage.BoundedFormula α n} (h : IsSigmaB i φ) :
      IsPiB (i + 1) φ
  | all {i n : ℕ} (t : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsPiB (i + 1) φ) :
      IsPiB (i + 1) (boundedAll t φ)
  | sharpEx {i n : ℕ} (s : BussLanguage.Term (α ⊕ Fin n))
      {φ : BussLanguage.BoundedFormula α (n + 1)} (h : IsPiB (i + 1) φ) :
      IsPiB (i + 1) (boundedEx (tLength s) φ)
  | imp {i n : ℕ} {φ ψ : BussLanguage.BoundedFormula α n} (h₁ : IsSigmaB (i + 1) φ)
      (h₂ : IsPiB (i + 1) ψ) : IsPiB (i + 1) (φ ⟹ ψ)

end

/-! ### BASIC and the induction schemes -/

/-- **BASIC.** Buss's finite set of open axioms fixing the meaning of the symbols of $L$: the
universal closures of the following 32 open formulas in the variables $x$, $y$, $z$, $u$, $v$,
where $1$ is $S0$ and $2$ is $SS0$.

1. $y\le x\to y\le Sx$
2. $x\ne Sx$
3. $0\le x$
4. $(x\le y\wedge x\ne y)\leftrightarrow Sx\le y$
5. $x\ne 0\to 2\cdot x\ne 0$
6. $y\le x\vee x\le y$
7. $(x\le y\wedge y\le x)\to x=y$
8. $(x\le y\wedge y\le z)\to x\le z$
9. $|0|=0$
10. $x\ne 0\to(|2\cdot x|=S|x|\wedge|S(2\cdot x)|=S|x|)$
11. $|S0|=S0$
12. $x\le y\to|x|\le|y|$
13. $|x\#y|=S(|x|\cdot|y|)$
14. $0\#y=S0$
15. $x\ne 0\to(1\#(2\cdot x)=2\cdot(1\#x)\wedge 1\#S(2\cdot x)=2\cdot(1\#x))$
16. $x\#y=y\#x$
17. $|x|=|y|\to x\#z=y\#z$
18. $|x|=|u|+|v|\to x\#y=(u\#y)\cdot(v\#y)$
19. $x\le x+y$
20. $(x\le y\wedge x\ne y)\to(S(2\cdot x)\le 2\cdot y\wedge S(2\cdot x)\ne 2\cdot y)$
21. $x+y=y+x$
22. $x+0=x$
23. $x+Sy=S(x+y)$
24. $(x+y)+z=x+(y+z)$
25. $x+y\le x+z\leftrightarrow y\le z$
26. $x\cdot 0=0$
27. $x\cdot Sy=x\cdot y+x$
28. $x\cdot y=y\cdot x$
29. $x\cdot(y+z)=x\cdot y+x\cdot z$
30. $S0\le x\to(x\cdot y\le x\cdot z\leftrightarrow y\le z)$
31. $x\ne 0\to|x|=S|\lfloor x/2\rfloor|$
32. $x=\lfloor y/2\rfloor\leftrightarrow(2\cdot x=y\vee S(2\cdot x)=y)$

Source: Pavel Pudlák, *Incompleteness in the finite domain*, *Bulletin of Symbolic Logic*
23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 2.2: the theories
$S_2$ and $S^i_2$); Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in
*Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2: the
theories $S^i_2$ and $T^i_2$). These sources name BASIC without listing it; the list is that
of Samuel R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/BAthesis/> (Section 2.2, pp. 30–31). -/
def BASIC : BussLanguage.Theory :=
  { -- 1. `y ≤ x → y ≤ Sx`, with `x = &0`, `y = &1`
    BoundedFormula.alls (n := 2) (Term.le (&1) (&0) ⟹ Term.le (&1) (tSucc (&0))),
    -- 2. `x ≠ Sx`
    BoundedFormula.alls (n := 1) (∼(&0 =' tSucc (&0))),
    -- 3. `0 ≤ x`
    BoundedFormula.alls (n := 1) (Term.le tZero (&0)),
    -- 4. `(x ≤ y ∧ x ≠ y) ↔ Sx ≤ y`
    BoundedFormula.alls (n := 2) (Term.le (&0) (&1) ⊓ ∼(&0 =' &1) ⇔ Term.le (tSucc (&0)) (&1)),
    -- 5. `x ≠ 0 → 2 · x ≠ 0`
    BoundedFormula.alls (n := 1)
      (∼(&0 =' tZero) ⟹ ∼(tMul (tSucc (tSucc tZero)) (&0) =' tZero)),
    -- 6. `y ≤ x ∨ x ≤ y`
    BoundedFormula.alls (n := 2) (Term.le (&1) (&0) ⊔ Term.le (&0) (&1)),
    -- 7. `(x ≤ y ∧ y ≤ x) → x = y`
    BoundedFormula.alls (n := 2) (Term.le (&0) (&1) ⊓ Term.le (&1) (&0) ⟹ &0 =' &1),
    -- 8. `(x ≤ y ∧ y ≤ z) → x ≤ z`, with `z = &2`
    BoundedFormula.alls (n := 3) (Term.le (&0) (&1) ⊓ Term.le (&1) (&2) ⟹ Term.le (&0) (&2)),
    -- 9. `|0| = 0`
    tLength tZero =' tZero,
    -- 10. `x ≠ 0 → (|2 · x| = S|x| ∧ |S(2 · x)| = S|x|)`
    BoundedFormula.alls (n := 1)
      (∼(&0 =' tZero) ⟹
        (tLength (tMul (tSucc (tSucc tZero)) (&0)) =' tSucc (tLength (&0)) ⊓
          tLength (tSucc (tMul (tSucc (tSucc tZero)) (&0))) =' tSucc (tLength (&0)))),
    -- 11. `|S0| = S0`
    tLength (tSucc tZero) =' tSucc tZero,
    -- 12. `x ≤ y → |x| ≤ |y|`
    BoundedFormula.alls (n := 2) (Term.le (&0) (&1) ⟹ Term.le (tLength (&0)) (tLength (&1))),
    -- 13. `|x # y| = S(|x| · |y|)`
    BoundedFormula.alls (n := 2)
      (tLength (tSmash (&0) (&1)) =' tSucc (tMul (tLength (&0)) (tLength (&1)))),
    -- 14. `0 # y = S0`, with `y = &0`
    BoundedFormula.alls (n := 1) (tSmash tZero (&0) =' tSucc tZero),
    -- 15. `x ≠ 0 → (1 # (2 · x) = 2 · (1 # x) ∧ 1 # S(2 · x) = 2 · (1 # x))`
    BoundedFormula.alls (n := 1)
      (∼(&0 =' tZero) ⟹
        (tSmash (tSucc tZero) (tMul (tSucc (tSucc tZero)) (&0)) ='
            tMul (tSucc (tSucc tZero)) (tSmash (tSucc tZero) (&0)) ⊓
          tSmash (tSucc tZero) (tSucc (tMul (tSucc (tSucc tZero)) (&0))) ='
            tMul (tSucc (tSucc tZero)) (tSmash (tSucc tZero) (&0)))),
    -- 16. `x # y = y # x`
    BoundedFormula.alls (n := 2) (tSmash (&0) (&1) =' tSmash (&1) (&0)),
    -- 17. `|x| = |y| → x # z = y # z`
    BoundedFormula.alls (n := 3)
      (tLength (&0) =' tLength (&1) ⟹ tSmash (&0) (&2) =' tSmash (&1) (&2)),
    -- 18. `|x| = |u| + |v| → x # y = (u # y) · (v # y)`, with `u = &2`, `v = &3`
    BoundedFormula.alls (n := 4)
      (tLength (&0) =' tAdd (tLength (&2)) (tLength (&3)) ⟹
        tSmash (&0) (&1) =' tMul (tSmash (&2) (&1)) (tSmash (&3) (&1))),
    -- 19. `x ≤ x + y`
    BoundedFormula.alls (n := 2) (Term.le (&0) (tAdd (&0) (&1))),
    -- 20. `(x ≤ y ∧ x ≠ y) → (S(2 · x) ≤ 2 · y ∧ S(2 · x) ≠ 2 · y)`
    BoundedFormula.alls (n := 2)
      (Term.le (&0) (&1) ⊓ ∼(&0 =' &1) ⟹
        (Term.le (tSucc (tMul (tSucc (tSucc tZero)) (&0))) (tMul (tSucc (tSucc tZero)) (&1)) ⊓
          ∼(tSucc (tMul (tSucc (tSucc tZero)) (&0)) =' tMul (tSucc (tSucc tZero)) (&1)))),
    -- 21. `x + y = y + x`
    BoundedFormula.alls (n := 2) (tAdd (&0) (&1) =' tAdd (&1) (&0)),
    -- 22. `x + 0 = x`
    BoundedFormula.alls (n := 1) (tAdd (&0) tZero =' &0),
    -- 23. `x + Sy = S(x + y)`
    BoundedFormula.alls (n := 2) (tAdd (&0) (tSucc (&1)) =' tSucc (tAdd (&0) (&1))),
    -- 24. `(x + y) + z = x + (y + z)`
    BoundedFormula.alls (n := 3) (tAdd (tAdd (&0) (&1)) (&2) =' tAdd (&0) (tAdd (&1) (&2))),
    -- 25. `x + y ≤ x + z ↔ y ≤ z`
    BoundedFormula.alls (n := 3) (Term.le (tAdd (&0) (&1)) (tAdd (&0) (&2)) ⇔ Term.le (&1) (&2)),
    -- 26. `x · 0 = 0`
    BoundedFormula.alls (n := 1) (tMul (&0) tZero =' tZero),
    -- 27. `x · Sy = x · y + x`
    BoundedFormula.alls (n := 2) (tMul (&0) (tSucc (&1)) =' tAdd (tMul (&0) (&1)) (&0)),
    -- 28. `x · y = y · x`
    BoundedFormula.alls (n := 2) (tMul (&0) (&1) =' tMul (&1) (&0)),
    -- 29. `x · (y + z) = x · y + x · z`
    BoundedFormula.alls (n := 3)
      (tMul (&0) (tAdd (&1) (&2)) =' tAdd (tMul (&0) (&1)) (tMul (&0) (&2))),
    -- 30. `S0 ≤ x → (x · y ≤ x · z ↔ y ≤ z)`
    BoundedFormula.alls (n := 3)
      (Term.le (tSucc tZero) (&0) ⟹
        (Term.le (tMul (&0) (&1)) (tMul (&0) (&2)) ⇔ Term.le (&1) (&2))),
    -- 31. `x ≠ 0 → |x| = S|⌊x/2⌋|`
    BoundedFormula.alls (n := 1)
      (∼(&0 =' tZero) ⟹ tLength (&0) =' tSucc (tLength (tHalf (&0)))),
    -- 32. `x = ⌊y/2⌋ ↔ (2 · x = y ∨ S(2 · x) = y)`
    BoundedFormula.alls (n := 2)
      (&0 =' tHalf (&1) ⇔
        (tMul (tSucc (tSucc tZero)) (&0) =' &1 ⊔ tSucc (tMul (tSucc (tSucc tZero)) (&0)) =' &1)) }

/-- **The induction axiom IND for a formula $\varphi$.** For a formula $\varphi(x,\vec y)$ in the
induction variable $x$ and $k$ parameters $\vec y$ (a formula whose free variables are among
$x$ and the parameters), the sentence

$$
\forall\vec y\,\bigl(\varphi(0,\vec y)\wedge\forall x\,(\varphi(x,\vec y)\to\varphi(x+1,\vec y))
\to\forall x\,\varphi(x,\vec y)\bigr),
$$

where $x+1$ is the term $x+S0$.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: IND and PIND). -/
def indAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) : BussLanguage.Sentence :=
  ((instantiate tZero φ ⊓ (φ ⟹ substBoundFormula (tAdd (&0) (tSucc tZero)) φ).all ⟹
    φ.all).relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls

/-- **The polynomial induction axiom PIND for a formula $\varphi$.** For a formula
$\varphi(x,\vec y)$ in the induction variable $x$ and $k$ parameters $\vec y$ (a formula whose
free variables are among $x$ and the parameters), the sentence

$$
\forall\vec y\,\bigl(\varphi(0,\vec y)\wedge\forall x\,(\varphi(\lfloor x/2\rfloor,\vec y)\to
\varphi(x,\vec y))\to\forall x\,\varphi(x,\vec y)\bigr).
$$

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: IND and PIND). -/
def pindAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) : BussLanguage.Sentence :=
  ((instantiate tZero φ ⊓ (substBoundFormula (tHalf (&0)) φ ⟹ φ).all ⟹
    φ.all).relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls

/-- **The length induction axiom LIND for a formula $\varphi$.** For a formula
$\varphi(x,\vec y)$ in the induction variable $x$ and $k$ parameters $\vec y$ (a formula whose
free variables are among $x$ and the parameters), the sentence

$$
\forall\vec y\,\bigl(\varphi(0,\vec y)\wedge\forall x\,(\varphi(x,\vec y)\to\varphi(x+1,\vec y))
\to\forall x\,\varphi(|x|,\vec y)\bigr),
$$

where $x+1$ is the term $x+S0$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the axiomatizations of $S^1_2$ and $S^i_2$; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>); Samuel R. Buss, *Bounded arithmetic and
propositional proof complexity*, in *Logic of Computation* (H. Schwichtenberg, ed.), Springer,
1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf>
(Section 2: the theories $S^i_2$ and $T^i_2$). -/
def lindAxiom {k : ℕ} (φ : BussLanguage.BoundedFormula (Fin k) 1) : BussLanguage.Sentence :=
  ((instantiate tZero φ ⊓ (φ ⟹ substBoundFormula (tAdd (&0) (tSucc tZero)) φ).all ⟹
    (substBoundFormula (tLength (&0)) φ).all).relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls

/-- **The induction scheme IND for a class $\Gamma$ of formulas.** The set of the IND axioms
of the formulas $\varphi(x,\vec y)$ in $\Gamma$, for every number $k$ of parameters $\vec y$.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: IND and PIND). -/
def IND (Γ : ∀ {k : ℕ}, BussLanguage.BoundedFormula (Fin k) 1 → Prop) : BussLanguage.Theory :=
  {σ | ∃ (k : ℕ) (φ : BussLanguage.BoundedFormula (Fin k) 1), Γ φ ∧ indAxiom φ = σ}

/-- **The polynomial induction scheme PIND for a class $\Gamma$ of formulas.** The set of the
PIND axioms of the formulas $\varphi(x,\vec y)$ in $\Gamma$, for every number $k$ of parameters
$\vec y$.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: IND and PIND). -/
def PIND (Γ : ∀ {k : ℕ}, BussLanguage.BoundedFormula (Fin k) 1 → Prop) : BussLanguage.Theory :=
  {σ | ∃ (k : ℕ) (φ : BussLanguage.BoundedFormula (Fin k) 1), Γ φ ∧ pindAxiom φ = σ}

/-- **The length induction scheme LIND for a class $\Gamma$ of formulas.** The set of the LIND
axioms of the formulas $\varphi(x,\vec y)$ in $\Gamma$, for every number $k$ of parameters
$\vec y$.

Source: Olaf Beyersdorff, *On the correspondence between arithmetic theories and propositional
proof systems – a survey*, *Mathematical Logic Quarterly* 55(2):116–137, 2009,
doi:10.1002/malq.200710069 (Section 5: the axiomatizations of $S^1_2$ and $S^i_2$; numbering of
the author's pre-review version deposited at White Rose Research Online,
<https://eprints.whiterose.ac.uk/id/eprint/74440/>); Samuel R. Buss, *Bounded arithmetic and
propositional proof complexity*, in *Logic of Computation* (H. Schwichtenberg, ed.), Springer,
1997, author's copy <https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf>
(Section 2: the theories $S^i_2$ and $T^i_2$). -/
def LIND (Γ : ∀ {k : ℕ}, BussLanguage.BoundedFormula (Fin k) 1 → Prop) : BussLanguage.Theory :=
  {σ | ∃ (k : ℕ) (φ : BussLanguage.BoundedFormula (Fin k) 1), Γ φ ∧ lindAxiom φ = σ}

/-! ### The theories -/

/-- **The theory $S^i_2$.** For $i\ge 0$, BASIC together with PIND for $\Sigma^b_i$-formulas:
the axioms of BASIC and the PIND axiom of every $\Sigma^b_i$-formula, with any number of
parameters.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: the fragments $S^i_2$
and $T^i_2$, which for $i=0$ use his larger class $\Sigma^b_0$, defining all polynomial-time
sets); Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in
*Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2: the
theories $S^i_2$ and $T^i_2$). -/
def S2i (i : ℕ) : BussLanguage.Theory :=
  BASIC ∪ PIND (IsSigmaB i)

/-- **The theory $T^i_2$.** For $i\ge 0$, BASIC together with IND for $\Sigma^b_i$-formulas:
the axioms of BASIC and the IND axiom of every $\Sigma^b_i$-formula, with any number of
parameters.

Source: Pavel Pudlák, *Some relations between subsystems of arithmetic and complexity of
computations*, in *Logic from Computer Science* (Y. N. Moschovakis, ed.), MSRI Publications 21,
Springer, 1992, pp. 499–519, doi:10.1007/978-1-4612-2822-6_19 (Section 2: the fragments $S^i_2$
and $T^i_2$, which for $i=0$ use his larger class $\Sigma^b_0$, defining all polynomial-time
sets); Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in
*Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2: the
theories $S^i_2$ and $T^i_2$). -/
def T2i (i : ℕ) : BussLanguage.Theory :=
  BASIC ∪ IND (IsSigmaB i)

/-- **The theory $S_2$.** The union $S_2=\bigcup_i S^i_2$ over all $i\ge 0$: BASIC together with
the PIND axiom of every formula that is in $\Sigma^b_i$ for some $i$.

Source: Pavel Pudlák, *Incompleteness in the finite domain*, *Bulletin of Symbolic Logic*
23(4):405–441, 2017, doi:10.1017/bsl.2017.32, arXiv:1601.01487v2 (Section 2.2: the theories
$S_2$ and $S^i_2$); Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in
*Logic of Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2: the
theories $S^i_2$ and $T^i_2$). -/
def S2 : BussLanguage.Theory :=
  ⋃ i, S2i i

/-- **The theory $T_2$.** The union $T_2=\bigcup_i T^i_2$ over all $i\ge 0$: BASIC together with
the IND axiom of every formula that is in $\Sigma^b_i$ for some $i$.

Source: Samuel R. Buss, *Bounded arithmetic and propositional proof complexity*, in *Logic of
Computation* (H. Schwichtenberg, ed.), Springer, 1997, author's copy
<https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf> (Section 2: the
theories $S^i_2$ and $T^i_2$). -/
def T2 : BussLanguage.Theory :=
  ⋃ i, T2i i

end Cslib.Logic.FOL.BoundedArithmetic
