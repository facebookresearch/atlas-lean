# Two-variable quantified modal logics with expanding domains are undecidable

For every propositional modal logic with a Kripke frame containing a point with infinitely many successors, the two-variable fragment of its quantified counterpart with expanding domains is undecidable; for many such logics, including K, K4, S4 and S5, already the monadic two-variable fragment is undecidable.

**Logics.** First-order modal formulas are built from predicate symbols of any arity (no constants, function symbols or equality), individual variables, $\wedge$, $\neg$, $\forall$ and $\Box$. For a propositional modal logic $L$, $\mathbf{Q}^e L$ is the set of formulas true in all predicate Kripke models with expanding domains (as for [quantified modal logics](quantified-modal-logic-ql.md)) whose underlying frames are frames for $L$. The *two-variable fragment* consists of the formulas with only two individual variables, the *monadic* two-variable fragment of those whose predicate symbols are moreover unary. A frame $(W, R)$ *contains a point with infinitely many successors* if some $w \in W$ has $wRv$ for all $v$ in an infinite $V \subseteq W$.

**Theorem (Kontchakov, Kurucz and Zakharyaschev).**

1. If $L$ has a Kripke frame that contains a point with infinitely many successors, then the two-variable fragment of $\mathbf{Q}^e L$ is undecidable (Theorem 2).
2. Suppose $L$ has a Kripke frame $(W, R)$ with a point $w_0$ and an infinite partition $(W_i)_{i \in I}$ of $W$ such that for all $i \in I$ and all $w$ with $w = w_0$ or $w_0 R w$ there is $v \in W_i$ with $wRv$. Then the monadic two-variable fragment of $\mathbf{Q}^e L$ is undecidable (Theorem 3).

The frames required in clause 2 exist for $\mathbf{K}$, $\mathbf{K4}$, $\mathbf{S4}$, $\mathbf{K4.3}$, $\mathbf{S4.3}$ and $\mathbf{S5}$ (an $\omega$-tree of depth 2, an infinite ascending chain, or an infinite cluster), so their monadic two-variable fragments with expanding domains, and with constant domains, are undecidable. Intuitionistic logic embeds into $\mathbf{Q}^e\mathbf{S4}$ by the Gödel translation, so the undecidability of [two-variable intuitionistic predicate logic](../../first-order-logic/intuitionistic-first-order-logic/undecidable-fragments/two-variable-intuitionistic-predicate-logic-is.md) gives that of the two-variable fragment of $\mathbf{Q}^e\mathbf{S4}$; clause 1 generalizes this and the constant-domain results of Gabbay and Shehtman (Section 3 of the source); transitive logics without frames containing infinite ascending chains, such as $\mathbf{GL}$ and $\mathbf{Grz}$, lie outside clause 2 (Section 4 of the source). For every logic between $\mathbf{QK}$ and $\mathbf{QGL}$, $\mathbf{QGrz}$ or $\mathbf{QKTB}$, Rybakov and Shkatov show undecidability already with [two variables and a single monadic letter](two-variable-monadic-quantified-modal-logics-are.md).

## Depends on

- [Quantified modal logic QL](quantified-modal-logic-ql.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Expansion

Clause 1 reduces the $\mathbb{N} \times \mathbb{N}$ tiling problem, which is equivalent to the tiling problem for the plane since by compactness both hold exactly when every finite square can be tiled, to satisfiability for the two-variable fragment of $\mathbf{Q}^e L$: for a finite set $T$ of tile types a two-variable sentence is built that is satisfiable over a frame for $L$ with a point with infinitely many successors iff $T$ tiles the quadrant. Clause 2 uses Kripke's idea of replacing binary atoms by modal formulas over unary atoms: the horizontal and vertical successor relations of the grid are expressed by $\Diamond(D(x) \wedge Q_H(y))$ and $\Diamond(D(x) \wedge Q_V(y))$ for fresh unary symbols, read along the partition of the frame.

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:10.2178/bsl/1122038996; read in the authors' open-access copy at <https://kuag19.github.io/homepage/expfo.pdf>: Section 3 (first-order modal logics with expanding domains, Theorems 2 and 3 and the examples following Theorem 3) and Section 4.
