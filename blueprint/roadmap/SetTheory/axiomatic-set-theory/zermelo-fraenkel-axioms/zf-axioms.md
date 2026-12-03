# Zermelo–Fraenkel set theory ZF as a first-order theory

The *language of set theory* is the first-order language with equality whose only non-logical
symbol is a binary relation symbol $\in$. *Zermelo–Fraenkel set theory* ZF is the following set of
sentences of this language. In the two schemata, $\varphi$ ranges over all formulas of the language,
and the displayed variables $u, v, v', x, y, z$ are pairwise distinct. In Separation, $\vec w$ lists
the free variables of $\varphi$ other than $u$, and neither $x$ nor $z$ occurs free in $\varphi$. In
Replacement, $\vec w$ lists the free variables of $\varphi$ other than $u$ and $v$, none of $x$, $y$
and $z$ occurs free in $\varphi$, $v'$ does not occur in $\varphi$ at all, and $\varphi(u, v', \vec w)$
is the result of replacing the free occurrences of $v$ in $\varphi$ by $v'$. These conditions only
keep the bound variables of each axiom from capturing parameters: every formula can be rewritten,
by renaming variables, into one that meets them, so a parameter that should bound the domain is
passed as a member of $\vec w$ under another name.

- Extensionality: $\forall x\,\forall y\,(\forall z\,(z \in x \leftrightarrow z \in y) \to x = y)$.
- Pairing: $\forall x\,\forall y\,\exists z\,\forall u\,(u \in z \leftrightarrow u = x \lor u = y)$.
- Union: $\forall x\,\exists z\,\forall u\,(u \in z \leftrightarrow \exists y\,(u \in y \land y \in x))$.
- Power set: $\forall x\,\exists z\,\forall u\,(u \in z \leftrightarrow \forall v\,(v \in u \to v \in x))$.
- Infinity: $\exists z\,\bigl(\exists x\,(x \in z \land \forall y\,\lnot\, y \in x) \land \forall u\,(u \in z \to \exists v\,(v \in z \land \forall w\,(w \in v \leftrightarrow w \in u \lor w = u)))\bigr)$.
- Separation, for each formula $\varphi(u, \vec w)$:
  $\forall \vec w\,\forall x\,\exists z\,\forall u\,(u \in z \leftrightarrow u \in x \land \varphi(u, \vec w))$.
- Replacement, for each formula $\varphi(u, v, \vec w)$:
  $\forall \vec w\,\bigl(\forall u\,\forall v\,\forall v'\,(\varphi(u, v, \vec w) \land \varphi(u, v', \vec w) \to v = v') \to \forall x\,\exists y\,\forall v\,(v \in y \leftrightarrow \exists u\,(u \in x \land \varphi(u, v, \vec w)))\bigr)$.
- Foundation (Regularity): $\forall x\,\bigl(\exists u\,(u \in x) \to \exists u\,(u \in x \land \forall v\,(v \in u \to \lnot\, v \in x))\bigr)$.

Since Separation and Replacement are schemata, ZF is an infinite, recursively enumerable set of
sentences. A statement $\mathrm{ZF} \vdash \sigma$ means that the sentence $\sigma$ is derivable in
first-order logic from these sentences; this is a property of the object theory, distinct from
reasoning that uses set-theoretic principles in the ambient metatheory. Some authors leave
Foundation out of ZF; here it is included, and the theory without it is called ZF without
Foundation.

## Depends on

- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 1 (the axioms of ZF in the language with one binary relation symbol $\in$),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Section 1.2.1 (ZF as a first-order
  theory; Separation and Replacement as schemata; the status of Regularity),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
