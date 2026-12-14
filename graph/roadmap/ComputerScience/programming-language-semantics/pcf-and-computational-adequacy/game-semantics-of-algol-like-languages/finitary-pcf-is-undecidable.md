# Loader: observational equivalence of finitary PCF is undecidable

For PCF₂, the strongly normalizing simply typed calculus over one ground type with constants tt, ff and ⊥ and a conditional, the observational preorder and equivalence are undecidable when the type is part of the input, so the fully abstract model has no effective presentation.

**Theorem (Loader, 2001).** Let $\mathrm{PCF}_2$ be the simply typed $\lambda$-calculus over a single ground type $B$ with three constants $\mathsf{tt}, \mathsf{ff}, \bot : B$ and a conditional $\mathsf{if}\; s \;\mathsf{then}\; a \;\mathsf{else}\; b : B$ for $s, a, b : B$, with no fixed-point operator. Its reductions ($\beta$, $\eta$, $\mathsf{if}\;\mathsf{tt}\;\mathsf{then}\;a\;\mathsf{else}\;b \to a$, $\mathsf{if}\;\mathsf{ff}\;\mathsf{then}\;a\;\mathsf{else}\;b \to b$, $\mathsf{if}\;\bot\;\mathsf{then}\;a\;\mathsf{else}\;b \to \bot$ and the commuting conversion for nested conditionals) are strongly normalizing and Church–Rosser, and the closed normal forms of type $B$ are exactly $\mathsf{tt}$, $\mathsf{ff}$ and $\bot$; here $\bot$ is the normal form of a diverging computation, not a third observable value. The observational preorder $\le$ is the logical relation with $x \le y$ on $\{\mathsf{tt}, \mathsf{ff}, \bot\}$ iff $x = \bot$ or $x = y$, extended to closed terms of type $B$ by comparing normal forms and to closed terms of type $A \Rightarrow C$ by $f \le g$ iff $f\, x \le g\, y$ whenever $x \le y$; observational equivalence is $a \equiv b$ iff $a \le b$ and $b \le a$. Both relations coincide with the usual contextual preorder and equivalence. Then:

1. The problem whose instances are a type $A$ and two closed $\mathrm{PCF}_2$ terms $s, t$ of type $A$, asking whether $s \le t$, is undecidable; so is the problem asking whether $s \equiv t$.
2. At each fixed type there are only finitely many $\equiv$-classes of closed terms, so for each fixed type both relations are decidable by a finite table; the undecidability is uniform in the type.
3. Consequently there is no effective presentation of the fully abstract model of $\mathrm{PCF}_2$ (the quotient of the closed terms of each type by $\equiv$): there is no algorithm that, given a type $A$, computes a finite set $M_A$, together with an algorithm that, given a closed term of type $A$, computes an element of $M_A$, such that two closed terms of type $A$ receive the same element exactly when they are observationally equivalent.

## Expansion

Part 2 is Loader's Lemma 4: by induction on types, the class of a closed term of type $A \Rightarrow C$ is determined by the function it induces from classes at $A$ to classes at $C$. Part 3 follows from part 1, since such a presentation would decide $\equiv$ by comparing the computed elements.

For part 1, Loader fixes a semi-Thue system over the alphabet $\{\mathsf{tt}, \mathsf{ff}\}$ with an initial word and finitely many rules whose derivability problem is undecidable. He first shows that decidability of $\equiv$ would make decidable the solvability, by a closed term $X$, of finite systems of equations $X\, a^i_1 \cdots a^i_n \equiv b^i$ with closed $a^i_j$ and $b^i \in \{\mathsf{tt}, \mathsf{ff}\}$ (Lemma 5), because one can build a term $F$ with $F \equiv \lambda X. \bot$ exactly when the system has no solution. He then encodes derivability in the fixed semi-Thue system as solvability of such systems, through a sequence of reductions from complicated terms to simpler ones. No fixed-point operator or machine divergence is used: the calculus is strongly normalizing, and the unboundedness comes from letting the type vary. Loader's earlier undecidability of $\lambda$-definability in the full type hierarchy over a finite set is a different theorem about a different model.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax and reductions of $\mathrm{PCF}_2$, with strong normalization, confluence and the shape of normal forms.
- The observational preorder as a logical relation, its basic properties (preorder, congruence, containing conversion) and agreement with the contextual definition.
- Semi-Thue systems over a two-letter alphabet and the undecidability of derivability for a fixed system.
- The reduction from solvability of systems of equations to equivalence, and the encoding of derivability as solvability.

## Depends on

- [Simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/ty.md)
- [Contextual approximation](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx.md)

## Proof depends on

- [Simple types](../../../type-systems-and-lambda-calculi/simply-typed-lambda-calculus/ty.md)
- [Contextual approximation](../operational-semantics-and-program-equivalence/generic-contextual-equivalence/ctx-approx.md)
- [One-step rewriting by a set of string rewriting rules](../../abstract-rewriting-systems/step.md)

## Sources

- R. Loader, "Finitary PCF is not decidable", *Theoretical Computer Science* 266(1–2) (2001), 341–364, [https://doi.org/10.1016/S0304-3975(00)00194-8](https://doi.org/10.1016/S0304-3975(00)00194-8) (Introduction; Definition 1 of $\mathrm{PCF}_2$; Definition 2 of the observational preorder and equivalence; Lemma 3, Lemma 4 and Lemma 5; the main undecidability theorem via semi-Thue systems).
