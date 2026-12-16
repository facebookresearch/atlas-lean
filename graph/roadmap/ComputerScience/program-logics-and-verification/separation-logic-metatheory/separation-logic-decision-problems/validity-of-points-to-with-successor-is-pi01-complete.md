# Validity in separation logic with points-to, zero and successor is Π⁰₁-complete

First-order logic over a finite heap on the natural numbers, with only equality, the points-to atom, zero and successor, and no separating conjunction or magic wand, has a $\Pi^0_1$-complete validity problem under its standard interpretation.

**The fragment $\mathrm{SL}_{\mathbb{N}}$ (Ito and Tatsuta).** Terms are $t ::= x \mid 0 \mid s(t)$ and formulas are

$$
A ::= t = t \mid t \hookrightarrow t \mid \neg A \mid A \wedge A \mid A \vee A \mid \exists x\, A \mid \forall x\, A.
$$

In the standard interpretation addresses and values are natural numbers, $0$ and $s$ denote zero and successor, a heap is a finite partial function $h : \mathbb{N} \rightharpoonup \mathbb{N}$, quantifiers range over $\mathbb{N}$, and $\sigma, h \models t_1 \hookrightarrow t_2$ holds iff $h(\sigma(t_1)) = \sigma(t_2)$. A formula is *valid* if $\sigma, h \models A$ for every variable assignment $\sigma$ and every heap $h$.

**Theorem (Ito and Tatsuta).** The set of valid $\mathrm{SL}_{\mathbb{N}}$ formulas is $\Pi^0_1$-complete; in particular validity of $\mathrm{SL}_{\mathbb{N}}$ formulas is undecidable.

Validity here is with respect to the standard interpretation over $\mathbb{N}$, not the usual separation logic validity that ranges over arbitrary sets of addresses. The fragment contains neither separating conjunction nor magic wand.

## Depends on

- [The arithmetical class Πₙ](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Model checking for $\mathrm{SL}_{\mathbb{N}}$ is decidable](model-checking-for-sl-n-is-decidable.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Variable assignment](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md)

## Expansion

Hardness: a translation $A \mapsto A^{\square\circ}$ maps each $\Pi^0_1$ sentence of Peano arithmetic to an $\mathrm{SL}_{\mathbb{N}}$ formula that is valid exactly when $A$ is true in the standard model; addition and multiplication are not available, so the translated formula refers to an operation table for addition, multiplication and inequality kept in the heap, guarded by a table heap condition. Truth of $\Pi^0_1$ sentences of arithmetic is $\Pi^0_1$-complete. The paper also gives a second undecidability proof from Trakhtenbrot's theorem on validity in all finite structures. Membership: model checking, deciding $\sigma, h \models A$ for a given assignment and finite heap, is decidable (Proposition 7.8), so validity, a universal statement over all assignments and heaps, is in $\Pi^0_1$.

- Prove that every [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) set of natural numbers many-one reduces to the set of $\Pi^0_1$ sentences of [Peano arithmetic](../../../../Logic/first-order-logic/peano-arithmetic-and-robinson-s-q/patheory.md) true in the standard model (used without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, Proposition 7.1).
- Define the translation $(\cdot)^\square$: for a $\Pi^0_1$ formula $A\equiv\forall x B$ of Peano arithmetic in which $B$ has only bounded quantifiers, $A^\square\equiv\forall x B'$, where $B'$ is the normal form of $B$ produced by the procedure in the proof of the source's Proposition 5.1 (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Definition 5.2).
- Define the table heap condition $H$ and the formulas $\mathrm{Add}$, $\mathrm{Mult}$ and $\mathrm{Ineq}$ of $\mathrm{SL}_{\mathbb{N}}$: writing $(t\hookrightarrow t_1,\ldots,t_n)$ for $t\hookrightarrow t_1\wedge\cdots\wedge s^{n-1}(t)\hookrightarrow t_n$ and $[t]$ for $s^3(t)$, $\mathrm{Add}(x,y,z)\equiv\forall a((a\hookrightarrow0,[x],[y])\to s^3(a)\hookrightarrow[z])$, $\mathrm{Mult}(x,y,z)\equiv\forall a((a\hookrightarrow1,[x],[y])\to s^3(a)\hookrightarrow[z])$, $\mathrm{Ineq}(x,y)\equiv\exists a(a\hookrightarrow2,[x],[y])$, and $H$ is the conjunction of $\forall ay((a\hookrightarrow0,[0],[y])\to s^3(a)\hookrightarrow[y])$, $\forall axy((a\hookrightarrow0,[s(x)],[y])\to\exists bz((b\hookrightarrow0,[x],[y],[z])\wedge s^3(a)\hookrightarrow[s(z)]))$, $\forall ay((a\hookrightarrow1,[0],[y])\to s^3(a)\hookrightarrow[0])$, $\forall axy((a\hookrightarrow1,[s(x)],[y])\to\exists bz((b\hookrightarrow1,[x],[y],[z])\wedge\exists cw((c\hookrightarrow0,[z],[y],[w])\wedge s^3(a)\hookrightarrow[w])))$, $\forall axy((a\hookrightarrow2,[s(x)],[y])\to\exists zb(y=s(z)\wedge(b\hookrightarrow2,[x],[z])))$ and $\forall axy((a\hookrightarrow2,[s(x)],[y])\to\exists b(b\hookrightarrow2,[x],[y]))$; so a heap holds addition, multiplication and inequality entries tagged $0$, $1$ and $2$, with arguments and results offset by $3$ (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Section 3 and Definition 4.2).
- Define the translation $(\cdot)^\circ$ of normal formulas of Peano arithmetic into $\mathrm{SL}_{\mathbb{N}}$ formulas, using $H$, $\mathrm{Add}$, $\mathrm{Mult}$ and $\mathrm{Ineq}$ as above: $B^\circ\equiv B^{\le}$ for quantifier-free $B$, where $B^{\le}$ replaces each positive occurrence of $t\le u$ by $H\to\neg\mathrm{Ineq}(u,t)\vee t=u$; $(\exists x\le t.B)^\circ\equiv H\to\neg\mathrm{Ineq}(t,t)\vee\exists x(\mathrm{Ineq}(x,t)\wedge B^\circ)$; $(\forall x\le t.B)^\circ\equiv H\to\forall x(\neg\mathrm{Ineq}(x,t)\vee B^\circ)$; $(\exists(x=t+u)B)^\circ\equiv H\to\exists x(\mathrm{Add}(t,u,x)\wedge B^\circ)$; $(\exists(x=t\times u)B)^\circ\equiv H\to\exists x(\mathrm{Mult}(t,u,x)\wedge B^\circ)$; and $(\forall xA)^\circ\equiv\forall xA^\circ$ (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Definition 4.4). The translation of the statement is $A\mapsto A^{\square\circ}=(A^\square)^\circ$.
- Prove that a $\Pi^0_1$ formula $A$ of Peano arithmetic is valid in the standard model if and only if $A^{\square\circ}$ is valid in the standard interpretation of $\mathrm{SL}_{\mathbb{N}}$ (Ito and Tatsuta, 2026, arXiv:2507.00465v4, Theorem 5.4).
- Prove that the translation $A \mapsto A^{\square\circ}$ is computable (used without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, Proposition 7.1).
- Prove that finite [variable assignments](../../../databases/conjunctive-queries/conjunctive-queries-and-the-chandra-merlin-theor/assign.md) and finite heaps can be coded computably by natural numbers (used without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Proposition 7.9, citing Shoenfield, 1967, Chapter 6).
- Prove that the complement of the [halting problem](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md) is a [$\Pi^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) set (used without proof in Ito and Tatsuta, 2026, arXiv:2507.00465v4, proof of Corollary 5.5, citing Shoenfield, 1967).

## Sources

- Sohei Ito and Makoto Tatsuta, "Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic", Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>; Theorem 7.10 (main statement), Propositions 7.1, 7.8 and 7.9, Theorem 5.4 and Corollary 5.5, and the definition of $\mathrm{SL}_{\mathbb{N}}$ in Section 3 of arXiv:2507.00465v4 (the copy read), <https://arxiv.org/abs/2507.00465v4>.
- arXiv:2507.00465v4 (2026), read; published as *Logical Methods in Computer Science* 22(2), Article 22, 2026.
