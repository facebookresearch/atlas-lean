/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.StringRewriting
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.PNat.Defs

/-!
# Bottom-up semi-Thue systems

A semi-Thue system over an alphabet `α` is a finite list `R` of rules `(u, v)`, written `u → v`
(`Cslib.Decidability.Rewriting.Rule`); a step rewrites a word `x u y` into `x v y`, and
`Cslib.Decidability.Rewriting.Derives R` is the derivation relation `→*_R`. Following Durand and
Sénizergues, the word `a₁ ⋯ aₙ` is read as the term `a₁(a₂(⋯ aₙ(#) ⋯))` with unary letters and
an end symbol `#`, so that letters further right lie deeper. Marks on the letters record how the
successive rewrites of a derivation proceed from right to left, and a derivation is `bu(k)` when
they never exceed `k`.

## Main definitions

* `MarkedWord`: a word followed by `#`, each of these symbols carrying a natural number, its mark;
  `MarkedWord.ofWord w` is `w#` with all marks `0`.
* `MarkedStep`: the marked step `x̄ ū z̄ ↦ x̄ v (z̄ ⊙ M)` with a rule `u → v`, where the letters of
  `v` get mark `0`, `z̄ ⊙ M` replaces every mark `m` of `z̄` by `max m M`, and `M` is one plus the
  largest mark of `x̄ ū`; `MarkedStep.IsWeaklyBottomUp` is Definition 3.7 of the source.
* `rewriteLTS R`: the rewriting steps of `R`, labelled by their position and rule. Marks depend on
  where each rule is applied, so a derivation is a list of such steps (`Cslib.LTS.MTr`), and
  `MarkedWord.markedSteps` computes its marked derivation.
* `IsWeaklyBottomUpDerivation`, `IsBuDerivation k`, `IsBuMinusDerivation k`: weakly bottom-up,
  `bu(k)` and `bu⁻(k)` derivations; the bound `k ≥ 1` is a positive natural number `k : ℕ+`.
* `IsBU k R`, `IsBUMinus k R`, `IsBottomUp R`: `R` is `BU(k)`, respectively `BU⁻(k)`, when any
  two words related by `→*_R` are related by a `bu(k)`-derivation, respectively a
  `bu⁻(k)`-derivation, and `R` is bottom-up when it is `BU(k)` for some `k ≥ 1`.
* `LengthIncreasing R`: every rule `u → v` of `R` has `|u| ≤ |v|`.
* `LeftBasic R`: Sénizergues' conditions C1 and C2 on the rules of `R`.

## Main statements

* `derives_iff_exists_mTr`: `→*_R` is the relation of the derivations of `rewriteLTS R`.
* `isBuDerivation_iff_isBuMinusDerivation`, `isBU_iff_isBUMinus`: for `k ≥ 1`, a derivation is
  `bu(k)` exactly when it is `bu⁻(k)`, so `BU(k)` and `BU⁻(k)` coincide.
* `isWeaklyBottomUpDerivation_and_not_isBuDerivation_one`: the page's example `ab → db → c`,
  derived from Example 3.6 of the source.

The page's two other results, Lemma 3.22 of the source and the preservation of regularity
(Section 4), are stated as wanted in `WantedExt.TheoryOfComputation.BottomUpSemiThueWanted`.

## References

* I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of Symbolic
  Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in arXiv:0903.2554v2:
  Section 3 (marked symbols and terms, marked rewriting, weakly bottom-up, `bu(k)` and `bu⁻(k)`
  derivations, and bottom-up systems), Section 2 (words viewed as terms), Section 4
  (preservation of recognizability) and the remark after Theorem 5.11 in Section 5.
* G. Sénizergues, "A polynomial algorithm testing partial confluence of basic semi-Thue
  systems", *Theoretical Computer Science* 192(1):55–75, 1998, doi:10.1016/S0304-3975(97)00145-X:
  Definition 2 (left-basic systems).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Rewriting

variable {α : Type*}

/-! ### Marked words and marked steps -/

/-- **Marked words.** A marked word over an alphabet $\alpha$ is a word $a_1 \cdots a_n$ over
$\alpha$ followed by the end symbol $\#$, each of these $n + 1$ symbols carrying a natural number,
its mark. The marked word $a_1^{m_1} \cdots a_n^{m_n} \#^{m}$ is given by the list
$(a_1, m_1), \dots, (a_n, m_n)$ of its letters with their marks and by the mark $m$ of $\#$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked symbols and terms) and Section 2 (words viewed as terms). -/
structure MarkedWord (α : Type*) where
  /-- The letters $a_1, \dots, a_n$, each with its mark. -/
  letters : List (α × ℕ)
  /-- The mark of the end symbol $\#$. -/
  endMark : ℕ

namespace MarkedWord

/-- **Unmarked words as marked words.** A word $w = a_1 \cdots a_n$ is the marked word $w\#$ with
all marks $0$, namely $a_1^0 \cdots a_n^0 \#^0$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked symbols and terms). -/
def ofWord (w : List α) : MarkedWord α := ⟨w.map fun a ↦ (a, 0), 0⟩

/-- **The marks of a marked word.** The marks of the marked word
$a_1^{m_1} \cdots a_n^{m_n} \#^{m}$ are $m_1, \dots, m_n$ followed by the mark $m$ of the end
symbol $\#$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked symbols and terms). -/
def marks (w : MarkedWord α) : List ℕ := w.letters.map Prod.snd ++ [w.endMark]

/-- **Raising the marks of a marked word.** For a marked word
$\bar z = a_1^{m_1} \cdots a_n^{m_n} \#^{m}$ and a natural number $M$,
$\bar z \odot M = a_1^{\max(m_1, M)} \cdots a_n^{\max(m_n, M)} \#^{\max(m, M)}$: every mark, the
mark of $\#$ included, is replaced by its maximum with $M$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting). -/
def raise (z : MarkedWord α) (M : ℕ) : MarkedWord α :=
  ⟨z.letters.map fun a ↦ (a.1, max a.2 M), max z.endMark M⟩

end MarkedWord

/-- **Marked steps.** A marked step consists of a marked prefix $\bar x$ and a marked factor
$\bar u$, both lists of letters with their marks, a word $v$, and a marked suffix $\bar z$, a
marked word, so ending with the marked end symbol $\#$. It is a step with the rule $u \to v$,
where $u$ is the word of the letters of $\bar u$, and it rewrites its source, the marked word
$\bar x \bar u \bar z$, into its target, the marked word $\bar x\, v\, (\bar z \odot M)$: the
letters of $\bar x$ keep their marks, the letters of $v$ get mark $0$, and every mark $m$ of
$\bar z$, the mark of $\#$ included, is replaced by $\max(m, M)$, where the bound $M$ of the step
is one plus the largest mark among the letters of $\bar x \bar u$, with $\max \emptyset = 0$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting), equations (11)–(14). -/
structure MarkedStep (α : Type*) where
  /-- The marked prefix $\bar x$. -/
  pre : List (α × ℕ)
  /-- The marked factor $\bar u$, which carries the letters of the left side $u$. -/
  factor : List (α × ℕ)
  /-- The right side $v$. -/
  rhs : List α
  /-- The marked suffix $\bar z$, ending with the marked end symbol. -/
  post : MarkedWord α

namespace MarkedStep

/-- **The rule of a marked step.** The marked step $(\bar x, \bar u, v, \bar z)$ is a step with
the rule $(u, v)$, where $u$ is the word of the letters of $\bar u$, its marks forgotten.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting), equations (11)–(14). -/
def rule (m : MarkedStep α) : Rule α := (m.factor.map Prod.fst, m.rhs)

/-- **The mark bound of a marked step.** For the marked step $(\bar x, \bar u, v, \bar z)$,
$M = 1 + \max \{\text{marks of the letters of } \bar x \bar u\}$, with $\max \emptyset = 0$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting), equations (11)–(14). -/
def bound (m : MarkedStep α) : ℕ :=
  ((m.pre ++ m.factor).map Prod.snd).foldr max 0 + 1

/-- **The marked word rewritten by a marked step.** The marked step $(\bar x, \bar u, v, \bar z)$
rewrites the marked word $\bar x \bar u \bar z$: the letters of $\bar x$, of $\bar u$ and of
$\bar z$ with their marks, followed by the end symbol of $\bar z$ with its mark.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting), equations (11)–(14). -/
def source (m : MarkedStep α) : MarkedWord α :=
  ⟨m.pre ++ m.factor ++ m.post.letters, m.post.endMark⟩

/-- **The marked word produced by a marked step.** The marked step $(\bar x, \bar u, v, \bar z)$
produces $\bar x\, v\, (\bar z \odot M)$, where $M$ is its mark bound: the letters of $\bar x$
with their marks, the letters of $v$ with mark $0$, and the letters of $\bar z$ and its end
symbol, every mark $m$ replaced by $\max(m, M)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting), equations (11)–(14). -/
def target (m : MarkedStep α) : MarkedWord α :=
  ⟨m.pre ++ m.rhs.map (fun a ↦ (a, 0)) ++ (m.post.raise m.bound).letters,
    (m.post.raise m.bound).endMark⟩

/-- **Weakly bottom-up marked steps.** The marked step $(\bar x, \bar u, v, \bar z)$ satisfies
Definition 3.7 of the source when, if $\bar u$ is nonempty (the left side $u$ is nonempty), the
first letter of $\bar u$ has mark $0$, and, if $\bar u$ is empty, every letter of $\bar x$ has
mark $0$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (weakly bottom-up), Definition 3.7. -/
def IsWeaklyBottomUp (m : MarkedStep α) : Prop :=
  match m.factor with
  | [] => ∀ a ∈ m.pre, a.2 = 0
  | a :: _ => a.2 = 0

end MarkedStep

/-! ### Derivations as lists of steps -/

/-- **Rewriting steps with their position.** For a list of rules $R$, the labelled transition
system on words, with labels the pairs of a natural number and a rule, that has a transition
$w \xrightarrow{(p, (u, v))} w'$ when $(u, v)$ is a rule of $R$ and there are words $x, y$ with
$|x| = p$, $w = x u y$ and $w' = x v y$: the step applies the rule $u \to v$ to the factor $u$ of
$w$ at position $p$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 2 (Remark 2.3: a derivation is a sequence of rewriting steps, each
given by a rule and a position). -/
def rewriteLTS (R : List (Rule α)) : LTS (List α) (ℕ × Rule α) where
  Tr w μ w' := μ.2 ∈ R ∧ ∃ x y, x.length = μ.1 ∧ w = x ++ μ.2.1 ++ y ∧ w' = x ++ μ.2.2 ++ y

namespace MarkedWord

/-- **The marked step of a rewriting step.** For a marked word $\bar w$ and a step
$(p, (u, v))$, the marked step with right side $v$ that splits $\bar w$ as
$\bar x \bar u \bar z$, where $\bar x$ is made of the first $p$ letters of $\bar w$ with their
marks, $\bar u$ of the next $|u|$ ones, and $\bar z$ of the remaining ones followed by the end
symbol of $\bar w$ with its mark (each part taking only the letters that remain, if $\bar w$ is
shorter).

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting). -/
def stepAt (w : MarkedWord α) (μ : ℕ × Rule α) : MarkedStep α where
  pre := w.letters.take μ.1
  factor := (w.letters.drop μ.1).take μ.2.1.length
  rhs := μ.2.2
  post := ⟨w.letters.drop (μ.1 + μ.2.1.length), w.endMark⟩

/-- **The marked derivation of a list of steps.** For a marked word $\bar s_0$ and steps
$\mu_1, \dots, \mu_n$, each a position and a rule, the marked steps
$\bar\mu_1, \dots, \bar\mu_n$, where $\bar\mu_i$ is the marked step of $\mu_i$ at
$\bar s_{i-1}$, as defined above, and $\bar s_i$ is the marked word that $\bar\mu_i$ produces.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting). -/
def markedSteps : MarkedWord α → List (ℕ × Rule α) → List (MarkedStep α)
  | _, [] => []
  | w, μ :: τ => w.stepAt μ :: (w.stepAt μ).target.markedSteps τ

/-- **The marked words along a marked derivation.** For a marked word $\bar s_0$ and steps
$\mu_1, \dots, \mu_n$, each a position and a rule, the marked words
$\bar s_0, \bar s_1, \dots, \bar s_n$: the starting marked word $\bar s_0$ and, for
$1 \le i \le n$, the marked word $\bar s_i$ produced by the $i$-th step of the marked
derivation of $\mu_1, \dots, \mu_n$ from $\bar s_0$, as defined above.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting). -/
def markedWords (w : MarkedWord α) (τ : List (ℕ × Rule α)) : List (MarkedWord α) :=
  w :: (w.markedSteps τ).map MarkedStep.target

end MarkedWord

/-! ### Bottom-up derivations and systems -/

/-- **Weakly bottom-up derivations.** A derivation from a word $s$ with steps
$\mu_1, \dots, \mu_n$, each a position and a rule, is weakly bottom-up when the marked derivation
of these steps from the unmarked word $s\#$ (all marks $0$) is weakly bottom-up: each of its
marked steps $(\bar x, \bar u, v, \bar z)$ satisfies Definition 3.7 of the source, that is, the
first letter of $\bar u$ has mark $0$ when $u$ is nonempty, and every letter of $\bar x$ has mark
$0$ when $u$ is empty.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (weakly bottom-up), Definitions 3.7 and 3.8. -/
def IsWeaklyBottomUpDerivation (s : List α) (τ : List (ℕ × Rule α)) : Prop :=
  ∀ m ∈ (MarkedWord.ofWord s).markedSteps τ, m.IsWeaklyBottomUp

/-- **$\mathrm{bu}(k)$-derivations.** For $k \ge 1$, a derivation from a word $s$ with steps
$\mu_1, \dots, \mu_n$, each a position and a rule, is $\mathrm{bu}(k)$ when it is weakly
bottom-up and every mark of every marked word $\bar s_0 = s\#, \bar s_1, \dots, \bar s_n$ along
the marked derivation of these steps from $s\#$, the marks of $\#$ included, is at most $k$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 ($\mathrm{bu}(k)$ and $\mathrm{bu}^-(k)$ derivations),
Definition 3.16. -/
def IsBuDerivation (k : ℕ+) (s : List α) (τ : List (ℕ × Rule α)) : Prop :=
  IsWeaklyBottomUpDerivation s τ ∧
    ∀ w ∈ (MarkedWord.ofWord s).markedWords τ, ∀ j ∈ w.marks, j ≤ k

/-- **$\mathrm{bu}^-(k)$-derivations.** For $k \ge 1$, a derivation from a word $s$ with steps
$\mu_1, \dots, \mu_n$, each a position and a rule, is $\mathrm{bu}^-(k)$ when it is weakly
bottom-up and, in every marked step $(\bar x, \bar u, v, \bar z)$ of the marked derivation of
these steps from $s\#$, every mark of the rewritten factor $\bar u$ is less than $k$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 ($\mathrm{bu}(k)$ and $\mathrm{bu}^-(k)$ derivations),
Definition 3.16. -/
def IsBuMinusDerivation (k : ℕ+) (s : List α) (τ : List (ℕ × Rule α)) : Prop :=
  IsWeaklyBottomUpDerivation s τ ∧
    ∀ m ∈ (MarkedWord.ofWord s).markedSteps τ, ∀ a ∈ m.factor, a.2 < k

/-- **$\mathrm{BU}(k)$ systems.** For $k \ge 1$, a list of rules $R$ is $\mathrm{BU}(k)$ when, for
all words $s, t$ with $s \to_R^* t$, there is a $\mathrm{bu}(k)$-derivation of $R$ from $s$ to
$t$: steps $\mu_1, \dots, \mu_n$ of $R$, each a position and a rule, leading from $s$ to $t$,
whose derivation from $s$ is $\mathrm{bu}(k)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (bottom-up systems), Definition 3.19. -/
def IsBU (k : ℕ+) (R : List (Rule α)) : Prop :=
  ∀ s t, Derives R s t → ∃ τ, (rewriteLTS R).MTr s τ t ∧ IsBuDerivation k s τ

/-- **$\mathrm{BU}^-(k)$ systems.** For $k \ge 1$, a list of rules $R$ is $\mathrm{BU}^-(k)$ when,
for all words $s, t$ with $s \to_R^* t$, there is a $\mathrm{bu}^-(k)$-derivation of $R$ from $s$
to $t$: steps $\mu_1, \dots, \mu_n$ of $R$, each a position and a rule, leading from $s$ to $t$,
whose derivation from $s$ is $\mathrm{bu}^-(k)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (bottom-up systems), Definition 3.19. -/
def IsBUMinus (k : ℕ+) (R : List (Rule α)) : Prop :=
  ∀ s t, Derives R s t → ∃ τ, (rewriteLTS R).MTr s τ t ∧ IsBuMinusDerivation k s τ

/-- **Bottom-up systems.** A list of rules $R$ is bottom-up when it is $\mathrm{BU}(k)$ for some
$k \ge 1$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (bottom-up systems). -/
def IsBottomUp (R : List (Rule α)) : Prop := ∃ k, IsBU k R

/-- **Length-increasing semi-Thue systems.** A list of rules $R$ is length-increasing when
$|u| \le |v|$ for every rule $(u, v)$ of $R$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 2 (semi-Thue systems). -/
def LengthIncreasing (R : List (Rule α)) : Prop :=
  ∀ r ∈ R, r.1.length ≤ r.2.length

/-- **Left-basic semi-Thue systems.** A list of rules $R$ is left-basic when it satisfies the
conditions C1 and C2 of Sénizergues: for all rules $(u, v)$ and $(u', v')$ of $R$ and all words
$x, y$,

* (C1) if $v = x u' y$, then $x$ and $y$ are empty: a left side occurs in a right side only as
  the whole right side;
* (C2) if $x v = u' y$, then $y$ is empty or $|y| \ge |v|$: there are no words $x, y$ with
  $x v = u' y$ and $0 < |y| < |v|$.

Source: G. Sénizergues, "A polynomial algorithm testing partial confluence of basic semi-Thue
systems", *Theoretical Computer Science* 192(1):55–75, 1998, doi:10.1016/S0304-3975(97)00145-X,
Definition 2 (conditions C1 and C2), read in the version on the author's web page. I. Durand and
G. Sénizergues, *Bottom-up rewriting for words and terms*, Journal of Symbolic Computation
67:93–121, 2015, read in arXiv:0903.2554v2, refer for this notion (proof of Lemma 3.22) to
conditions C1 and C2 of Section 2.5 of G. Sénizergues, *Formal languages & word-rewriting*, in
Term Rewriting (Font Romeu, 1993), LNCS 909:75–94, 1995, read in its French version
*Langages formels et réécriture* on the author's web page, where Sections 2.5 and 2.6 give an
equivalent definition: there C2 leaves out the case of an empty $x$, which C1 covers. -/
structure LeftBasic (R : List (Rule α)) : Prop where
  /-- (C1) A left side occurs in a right side only as the whole right side. -/
  embed : ∀ r ∈ R, ∀ r' ∈ R, ∀ x y : List α, r.2 = x ++ r'.1 ++ y → x = [] ∧ y = []
  /-- (C2) No words $x, y$ satisfy $x v = u' y$ and $0 < |y| < |v|$, for rules $(u, v)$ and
  $(u', v')$. -/
  overlap : ∀ r ∈ R, ∀ r' ∈ R, ∀ x y : List α, x ++ r.2 = r'.1 ++ y →
    y = [] ∨ r.2.length ≤ y.length

/-! ### Derivations of `rewriteLTS` -/

theorem exists_rewriteLTS_tr_iff_step {R : List (Rule α)} {w w' : List α} :
    (∃ μ, (rewriteLTS R).Tr w μ w') ↔ Step R w w' := by
  constructor
  · rintro ⟨⟨p, l, r⟩, hmem, x, y, -, rfl, rfl⟩
    exact Step.mk x y hmem
  · rintro ⟨u, v, hmem⟩
    exact ⟨(u.length, _), hmem, u, v, rfl, rfl, rfl⟩

theorem rewriteLTS_tr_iff {R : List (Rule α)} {w w' : List α} {p : ℕ} {u v : List α} :
    (rewriteLTS R).Tr w (p, (u, v)) w' ↔ (u, v) ∈ R ∧ p + u.length ≤ w.length ∧
      (w.drop p).take u.length = u ∧ w' = w.take p ++ v ++ w.drop (p + u.length) := by
  constructor
  · rintro ⟨hmem, x, y, rfl, rfl, rfl⟩
    exact ⟨hmem, by simp, by simp, by simp⟩
  · rintro ⟨hmem, hle, hfac, rfl⟩
    refine ⟨hmem, w.take p, w.drop (p + u.length), by simp; omega, ?_, rfl⟩
    conv_lhs => rw [← List.take_append_drop p w, ← List.take_append_drop u.length (w.drop p)]
    rw [hfac, List.drop_drop, List.append_assoc]

/-- **Derivations as lists of steps.** For a list of rules $R$, a word $s$ derives a word $t$
exactly when there are steps $\mu_1, \dots, \mu_n$ of $R$, each a position and a rule, leading
from $s$ to $t$: there are words $s = w_0, w_1, \dots, w_n = t$ such that each $\mu_i = (p, (u, v))$
has $(u, v)$ in $R$ and $w_i$ is obtained from $w_{i-1}$ by replacing its factor $u$ at position
$p$ by $v$.

Source: derived here. It encodes, for words, the derivations of I. Durand and G. Sénizergues,
"Bottom-up rewriting for words and terms", *Journal of Symbolic Computation* 67:93–121, 2015,
doi:10.1016/j.jsc.2014.06.001; read in arXiv:0903.2554v2: Section 2 (Remark 2.3: a derivation is
a sequence of rewriting steps, each given by a rule and a position). -/
theorem derives_iff_exists_mTr {R : List (Rule α)} {s t : List α} :
    Derives R s t ↔ ∃ τ, (rewriteLTS R).MTr s τ t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], LTS.MTr.refl⟩
    | tail _ hs ih =>
      obtain ⟨τ, hτ⟩ := ih
      obtain ⟨μ, hμ⟩ := exists_rewriteLTS_tr_iff_step.mpr hs
      exact ⟨τ ++ [μ], LTS.MTr.stepR _ hτ hμ⟩
  · rintro ⟨τ, hτ⟩
    induction hτ with
    | refl => exact Derives.refl _
    | stepL htr _ ih =>
      exact Relation.ReflTransGen.head (exists_rewriteLTS_tr_iff_step.mp ⟨_, htr⟩) ih

/-! ### Marked derivations -/

namespace MarkedWord

@[simp]
theorem markedSteps_nil (w : MarkedWord α) : w.markedSteps [] = [] := rfl

@[simp]
theorem markedSteps_cons (w : MarkedWord α) (μ : ℕ × Rule α) (τ : List (ℕ × Rule α)) :
    w.markedSteps (μ :: τ) = w.stepAt μ :: (w.stepAt μ).target.markedSteps τ := rfl

@[simp]
theorem markedWords_nil (w : MarkedWord α) : w.markedWords [] = [w] := rfl

theorem markedWords_cons (w : MarkedWord α) (μ : ℕ × Rule α) (τ : List (ℕ × Rule α)) :
    w.markedWords (μ :: τ) = w :: (w.stepAt μ).target.markedWords τ := rfl

@[simp]
theorem source_stepAt (w : MarkedWord α) (μ : ℕ × Rule α) : (w.stepAt μ).source = w := by
  obtain ⟨l, e⟩ := w
  change (⟨l.take μ.1 ++ (l.drop μ.1).take μ.2.1.length ++ l.drop (μ.1 + μ.2.1.length), e⟩ :
    MarkedWord α) = ⟨l, e⟩
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

end MarkedWord

private theorem foldr_max_lt {l : List ℕ} {k : ℕ} (hk : 0 < k) (h : ∀ j ∈ l, j < k) :
    l.foldr max 0 < k := by
  induction l with
  | nil => exact hk
  | cons a l ih =>
    exact max_lt (h a (List.mem_cons_self ..)) (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

theorem MarkedWord.marks_raise (z : MarkedWord α) (M : ℕ) :
    (z.raise M).marks = z.marks.map (max · M) := by
  simp [MarkedWord.raise, MarkedWord.marks, Function.comp_def]

theorem MarkedStep.marks_source (m : MarkedStep α) :
    m.source.marks = (m.pre ++ m.factor).map Prod.snd ++ m.post.marks := by
  simp [MarkedStep.source, MarkedWord.marks]

theorem MarkedStep.marks_target (m : MarkedStep α) :
    m.target.marks =
      (m.pre ++ m.rhs.map (fun a ↦ (a, 0))).map Prod.snd ++ m.post.marks.map (max · m.bound) := by
  rw [← MarkedWord.marks_raise]
  simp [MarkedStep.target, MarkedWord.marks]

/-- One weakly bottom-up marked step whose rewritten marks are less than `k` keeps the marks of a
marked word nondecreasing from left to right and at most `k`. -/
private theorem marks_target_stepAt {k : ℕ} (hk : 0 < k) {w : MarkedWord α}
    (hsorted : w.marks.Pairwise (· ≤ ·)) (hle : ∀ j ∈ w.marks, j ≤ k) {μ : ℕ × Rule α}
    (hwbu : (w.stepAt μ).IsWeaklyBottomUp) (hfac : ∀ a ∈ (w.stepAt μ).factor, a.2 < k) :
    (w.stepAt μ).target.marks.Pairwise (· ≤ ·) ∧ ∀ j ∈ (w.stepAt μ).target.marks, j ≤ k := by
  set m := w.stepAt μ with hm
  rw [← MarkedWord.source_stepAt w μ, ← hm, MarkedStep.marks_source] at hsorted hle
  rw [List.map_append, List.pairwise_append, List.pairwise_append] at hsorted
  -- The letters of `x̄` have mark `0`.
  have hpre : ∀ a ∈ m.pre, a.2 = 0 := by
    unfold MarkedStep.IsWeaklyBottomUp at hwbu
    cases hf : m.factor with
    | nil => rw [hf] at hwbu; exact hwbu
    | cons f fs =>
      rw [hf] at hwbu
      intro a ha
      have hf0 : f.2 = 0 := hwbu
      have := hsorted.1.2.2 a.2 (List.mem_map_of_mem ha) f.2
        (List.mem_map_of_mem (hf ▸ List.mem_cons_self ..))
      omega
  -- The mark bound is at most `k`.
  have hbound : m.bound ≤ k := by
    have : ((m.pre ++ m.factor).map Prod.snd).foldr max 0 < k := by
      refine foldr_max_lt hk fun j hj ↦ ?_
      simp only [List.map_append, List.mem_append, List.mem_map] at hj
      rcases hj with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [hpre a ha]; exact hk
      · exact hfac a ha
    exact this
  -- The marks of `x̄ v` are `0`.
  have hzero : ∀ j ∈ (m.pre ++ m.rhs.map (fun a ↦ (a, 0))).map Prod.snd, j = 0 := by
    intro j hj
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map] at hj
    rcases hj with ⟨a, ha, rfl⟩ | ⟨a, -, rfl⟩
    · exact hpre a ha
    · rfl
  rw [MarkedStep.marks_target, List.pairwise_append]
  refine ⟨⟨List.pairwise_of_forall_mem_list fun a ha b _ ↦ (hzero a ha).symm ▸ Nat.zero_le b,
    hsorted.2.1.map _ fun a b hab ↦ max_le_max_right _ hab,
    fun a ha b _ ↦ (hzero a ha).symm ▸ Nat.zero_le b⟩, fun j hj ↦ ?_⟩
  rcases List.mem_append.mp hj with hj | hj
  · rw [hzero j hj]; exact Nat.zero_le k
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    exact max_le (hle i (List.mem_append_right _ hi)) hbound

/-- Along a marked derivation whose steps are weakly bottom-up with rewritten marks less than `k`,
from a marked word whose marks are nondecreasing and at most `k`, every mark is at most `k`. -/
private theorem marks_le_of_markedSteps {k : ℕ} (hk : 0 < k) :
    ∀ (τ : List (ℕ × Rule α)) (w : MarkedWord α), w.marks.Pairwise (· ≤ ·) →
      (∀ j ∈ w.marks, j ≤ k) →
      (∀ m ∈ w.markedSteps τ, m.IsWeaklyBottomUp ∧ ∀ a ∈ m.factor, a.2 < k) →
      ∀ v ∈ w.markedWords τ, ∀ j ∈ v.marks, j ≤ k
  | [], w, _, hle, _ => by simpa using hle
  | μ :: τ, w, hsorted, hle, hsteps => by
    have h₀ := hsteps (w.stepAt μ) (by simp)
    obtain ⟨hsorted', hle'⟩ := marks_target_stepAt hk hsorted hle h₀.1 h₀.2
    intro v hv
    rw [MarkedWord.markedWords_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hle
    · exact marks_le_of_markedSteps hk τ _ hsorted' hle'
        (fun m hm ↦ hsteps m (by simp [hm])) v hv

/-- **$\mathrm{bu}(k)$ and $\mathrm{bu}^-(k)$ derivations coincide for semi-Thue systems.** For
every $k \ge 1$, every word $s$ and all steps $\mu_1, \dots, \mu_n$, each a position and a rule,
the derivation from $s$ with these steps is $\mathrm{bu}(k)$ if and only if it is
$\mathrm{bu}^-(k)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: the remark after Theorem 5.11 in Section 5, which concludes it for systems;
the statement for derivations is derived here. -/
theorem isBuDerivation_iff_isBuMinusDerivation (k : ℕ+) (s : List α)
    (τ : List (ℕ × Rule α)) : IsBuDerivation k s τ ↔ IsBuMinusDerivation k s τ := by
  constructor
  · rintro ⟨hwbu, hle⟩
    refine ⟨hwbu, fun m hm a ha ↦ ?_⟩
    have hend : m.target.endMark ≤ k :=
      hle _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)) _ (by simp [MarkedWord.marks])
    have hmem : a.2 ∈ (m.pre ++ m.factor).map Prod.snd :=
      List.mem_map_of_mem (List.mem_append_right _ ha)
    have hlt : a.2 < m.bound := Nat.lt_succ_of_le (List.le_max_of_le' 0 hmem le_rfl)
    have hbound : m.bound ≤ m.target.endMark := le_max_right _ _
    omega
  · rintro ⟨hwbu, hlt⟩
    refine ⟨hwbu, marks_le_of_markedSteps k.pos τ _ ?_ ?_ fun m hm ↦ ⟨hwbu m hm, hlt m hm⟩⟩
    · refine List.pairwise_of_forall_mem_list fun a ha b _ ↦ ?_
      simp only [MarkedWord.ofWord, MarkedWord.marks, List.map_map, List.mem_append,
        List.mem_map, List.mem_singleton] at ha
      rcases ha with ⟨_, -, rfl⟩ | rfl <;> exact Nat.zero_le b
    · intro j hj
      simp only [MarkedWord.ofWord, MarkedWord.marks, List.map_map, List.mem_append,
        List.mem_map, List.mem_singleton] at hj
      rcases hj with ⟨_, -, rfl⟩ | rfl <;> exact Nat.zero_le _

/-- **$\mathrm{BU}(k)$ and $\mathrm{BU}^-(k)$ coincide for semi-Thue systems.** For every list of
rules $R$ and every $k \ge 1$, $R$ is $\mathrm{BU}(k)$ if and only if $R$ is $\mathrm{BU}^-(k)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: the remark after Theorem 5.11 in Section 5. -/
theorem isBU_iff_isBUMinus (k : ℕ+) (R : List (Rule α)) : IsBU k R ↔ IsBUMinus k R := by
  simp only [IsBU, IsBUMinus, isBuDerivation_iff_isBuMinusDerivation]

/-- **A weakly bottom-up derivation that is not $\mathrm{bu}(1)$.** Let $a, b, c, d$ be letters
of an alphabet $\alpha$, not necessarily distinct, and let $R$ be the rules $a \to d$ and
$db \to c$. The steps $(0, a \to d)$ and $(0, db \to c)$ form a derivation $ab \to db \to c$ of
$R$; the marked words along its marked derivation from $ab\#$ are $a^0 b^0 \#^0$, $d^0 b^1 \#^1$
and $c^0 \#^2$; and this derivation is weakly bottom-up but not $\mathrm{bu}(1)$.

Source: I. Durand and G. Sénizergues, "Bottom-up rewriting for words and terms", *Journal of
Symbolic Computation* 67:93–121, 2015, doi:10.1016/j.jsc.2014.06.001; read in
arXiv:0903.2554v2: Section 3 (marked rewriting, weakly bottom-up, $\mathrm{bu}(k)$ and
$\mathrm{bu}^-(k)$ derivations). The derivation and its marked words are the word form
(Section 2.5) of the steps $f(h(a)) \to g(h^1(a^1)) \to i(a^2)$ of Example 3.6, with the rules
$f(x) \to g(x)$ and $g(h(x)) \to i(x)$ of Example 3.1, writing $a, d, b, c$ for the unary symbols
$f, g, h, i$ and $\#$ for the constant $a$; that the derivation is weakly bottom-up and not
$\mathrm{bu}(1)$ is derived here. -/
theorem isWeaklyBottomUpDerivation_and_not_isBuDerivation_one (a b c d : α) :
    (rewriteLTS [([a], [d]), ([d, b], [c])]).MTr [a, b]
        [(0, ([a], [d])), (0, ([d, b], [c]))] [c] ∧
      (MarkedWord.ofWord [a, b]).markedWords [(0, ([a], [d])), (0, ([d, b], [c]))] =
        [⟨[(a, 0), (b, 0)], 0⟩, ⟨[(d, 0), (b, 1)], 1⟩, ⟨[(c, 0)], 2⟩] ∧
      IsWeaklyBottomUpDerivation [a, b] [(0, ([a], [d])), (0, ([d, b], [c]))] ∧
      ¬IsBuDerivation 1 [a, b] [(0, ([a], [d])), (0, ([d, b], [c]))] := by
  have hwords : (MarkedWord.ofWord [a, b]).markedWords [(0, ([a], [d])), (0, ([d, b], [c]))] =
      [⟨[(a, 0), (b, 0)], 0⟩, ⟨[(d, 0), (b, 1)], 1⟩, ⟨[(c, 0)], 2⟩] := rfl
  refine ⟨?_, hwords, ?_, fun h ↦ ?_⟩
  · refine LTS.MTr.stepL ⟨by simp, [], [b], rfl, rfl, rfl⟩
      (LTS.MTr.stepL ⟨by simp, [], [], rfl, rfl, rfl⟩ LTS.MTr.refl)
  · intro m hm
    change m ∈ [⟨[], [(a, 0)], [d], ⟨[(b, 0)], 0⟩⟩, ⟨[], [(d, 0), (b, 1)], [c], ⟨[], 1⟩⟩] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> rfl
  · have := h.2 ⟨[(c, 0)], 2⟩ (by rw [hwords]; simp) 2 (by simp [MarkedWord.marks])
    exact absurd this (by decide)

end Cslib.Decidability.Rewriting
