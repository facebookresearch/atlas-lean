# Terms translate into three-variable formulas

This page asks whether each binary relation that a term of the calculus of relations denotes on a model can also be defined by a first-order formula with equality that uses at most three variables, read on two of those variables.

Let $A$ be a set of *characters* (binary relation letters). The *terms* over $A$ are given by

$$
t, u ::= a \mid t \cdot u \mid t^- \mid t \cup u \mid t^\smile \mid 1 \qquad (a \in A).
$$

A *model* $M$ over $A$ is a nonempty set $|M|$ with a binary relation $R^M(a) \subseteq |M|^2$ for each $a \in A$. The value $[\![t]\!]_M \subseteq |M|^2$ is defined by $[\![a]\!]_M = R^M(a)$, relational composition $[\![t \cdot u]\!]_M = \{(v, v') \mid \exists v''\ (v, v'') \in [\![t]\!]_M,\ (v'', v') \in [\![u]\!]_M\}$, complement relative to $|M|^2$, union, converse $[\![t^\smile]\!]_M = \{(v', v) \mid (v, v') \in [\![t]\!]_M\}$, and $[\![1]\!]_M = \{(v, v) \mid v \in |M|\}$.

Let $V$ be a countably infinite set of variables. The first-order formulas over $A$ with equality are given by $\varphi, \psi ::= a(x, y) \mid x = y \mid \varphi \vee \psi \mid \exists x\, \varphi \mid \neg \varphi$, with $a \in A$ and $x, y \in V$. An *interpretation* on $M$ is a function $I \colon V \to |M|$, and $I[v/x]$ is $I$ with the value at $x$ replaced by $v$. Then $(M, I) \models a(x, y)$ iff $(I(x), I(y)) \in R^M(a)$; $(M, I) \models x = y$ iff $I(x) = I(y)$; $(M, I) \models \varphi \vee \psi$ iff $(M, I) \models \varphi$ or $(M, I) \models \psi$; $(M, I) \models \neg \varphi$ iff $(M, I) \models \varphi$ fails; and $(M, I) \models \exists x\, \varphi$ iff $(M, I[v/x]) \models \varphi$ for some $v \in |M|$. $\mathrm{FO}3^=_A$ is the set of such formulas that contain at most three distinct variables (a variable may be quantified again). The binary relation that $\varphi$ defines on $M$ with respect to variables $x, y$ is $[\![\varphi]\!]_M^{x,y} = \{(I(x), I(y)) \mid (M, I) \models \varphi\}$. Let $x_1, x_2, x_3$ be three distinct variables.

**Lemma.** With equality, three-variable first-order logic over binary relations defines every binary relation that a term of the calculus of relations defines: for every term $t$ over $A$ and all distinct $i, j \in \{1, 2, 3\}$ there is a formula $\varphi$ of $\mathrm{FO}3^=_A$ such that $[\![t]\!]_M = [\![\varphi]\!]_M^{x_i, x_j}$ for every model $M$ over $A$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The translation of a term into a three-variable first-order formula defining the same relation proceeds by recursion on the term, reusing the bound variable for composition: $t \cdot u$ becomes $\exists x_3\,(\varphi_t(x_1, x_3) \wedge \varphi_u(x_3, x_2))$ with the variables renamed so that three suffice.

## Sources

- Y. Nakamura, "The Undecidability of FO3 and the Calculus of Relations with Just One Binary Relation", in *Logic and Its Applications (ICLA 2019)*, Lecture Notes in Computer Science 11600, Springer, 2019, pp. 108–120, <https://doi.org/10.1007/978-3-662-58771-3_11>; numbers from the corrected long version arXiv:2610.35770v1, <https://arxiv.org/abs/2610.35770v1>: Section 2, Lemma 3.
- A. Tarski and S. Givant, *A Formalization of Set Theory without Variables*, American Mathematical Society Colloquium Publications 41, 1987, <https://doi.org/10.1090/coll/041>: p. 28; not read directly here: this clause rests on its statement in the arXiv copy of the first source above (Lemma 3).
