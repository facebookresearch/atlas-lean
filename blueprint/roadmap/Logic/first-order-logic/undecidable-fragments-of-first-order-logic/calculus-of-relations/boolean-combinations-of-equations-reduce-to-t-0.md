# Boolean combinations of equations reduce to t = 0

This page is about formulas of the calculus of relations built from equations between terms by disjunction and negation. It asks whether every such Boolean combination can be replaced by a single equation that holds in exactly the same models.

Let $A$ be a set of *characters* (binary relation letters). The *terms* over $A$ are given by

$$
t, u ::= a \mid t \cdot u \mid t^- \mid t \cup u \mid t^\smile \mid 1 \qquad (a \in A).
$$

A *model* $M$ over $A$ is a nonempty set $|M|$ with a binary relation $R^M(a) \subseteq |M|^2$ for each $a \in A$. The value $[\![t]\!]_M \subseteq |M|^2$ is defined by $[\![a]\!]_M = R^M(a)$, relational composition $[\![t \cdot u]\!]_M = \{(v, v') \mid \exists v''\ (v, v'') \in [\![t]\!]_M,\ (v'', v') \in [\![u]\!]_M\}$, complement relative to $|M|^2$, union, converse $[\![t^\smile]\!]_M = \{(v', v) \mid (v, v') \in [\![t]\!]_M\}$, and $[\![1]\!]_M = \{(v, v) \mid v \in |M|\}$. An *equational formula* is an expression $t = u$ with $t, u$ terms, and $M \models t = u$ iff $[\![t]\!]_M = [\![u]\!]_M$. Abbreviations: $t \cap u = (t^- \cup u^-)^-$, $\top = a \cup a^-$, $0 = a \cap a^-$ for a character $a \in A$, so that $[\![0]\!]_M = \emptyset$.

A *Boolean combination of equations* (formula of the calculus of relations) over $A$ is given by $\varphi, \psi ::= t = u \mid \varphi \vee \psi \mid \neg \varphi$, with $t, u$ terms over $A$. Here $M \models \varphi \vee \psi$ iff $M \models \varphi$ or $M \models \psi$, and $M \models \neg \varphi$ iff $M \models \varphi$ fails.

**Lemma.** Boolean combinations of equations reduce to single equations of the form $t = 0$ without using converse or the identity: for every Boolean combination of equations $\varphi$ over $A$ there is a term $t$ over $A$ such that, for every model $M$ over $A$, $M \models \varphi$ iff $M \models t = 0$, and the passage from $\varphi$ to $t$ introduces neither ${}^\smile$ nor $1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Nakamura, "The Undecidability of FO3 and the Calculus of Relations with Just One Binary Relation", in *Logic and Its Applications (ICLA 2019)*, Lecture Notes in Computer Science 11600, Springer, 2019, pp. 108–120, <https://doi.org/10.1007/978-3-662-58771-3_11>; numbers from the corrected long version arXiv:2610.35770v1, <https://arxiv.org/abs/2610.35770v1>: Section 2, Lemma 2.
