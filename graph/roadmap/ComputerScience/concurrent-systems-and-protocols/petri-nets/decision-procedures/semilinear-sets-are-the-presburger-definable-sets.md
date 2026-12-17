# Semilinear sets are the sets definable in Presburger arithmetic

A set $X \subseteq \mathbb{N}^k$ is [semilinear](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md) if and only if there is a formula $\varphi(x_1, \dots, x_k)$ of Presburger arithmetic, the first-order theory of $(\mathbb{N}, 0, +, <)$, such that $X = \{ (n_1, \dots, n_k) \mid \mathbb{N} \models \varphi(n_1, \dots, n_k) \}$; both translations are effective.

## Depends on

- [Semilinear set of vectors](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/is-semilinear.md)
## Proof depends on


- [Quantifier elimination for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)
- [Semilinear sets are closed under union](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/parikh-images-and-semilinear-sets/union.md)
- [The intersection of two finitely generated integer vector monoids is finitely generated](intersection-of-period-monoids.md)
- [Intersecting two monoid translates yields finitely many translates of their common monoid](intersection-of-monoid-translates.md)

## Expansion

Union closure is linked. The two intersection lemmas give closure under intersection by distributing over the finite unions of linear sets. The remaining proof steps are:

- Give an effective intersection construction from finite linear-set descriptions, and establish effective closure under complement in $\mathbb{N}^k$ and under coordinate projection. For the effective equivalence, see S. Ginsburg and E. H. Spanier, “Semigroups, Presburger formulas, and languages”, *Pacific Journal of Mathematics* 16(2):285–296, 1966, Theorem 1.3 (p. 288).
- Construct semilinear descriptions for the solution sets of atomic linear inequalities and congruences. Use Boolean closure to extend the construction to quantifier-free formulas, and use the linked quantifier elimination theorem to obtain the translation for arbitrary formulas. For the effective translation from formulas to semilinear descriptions, see Ginsburg and Spanier (1966), Theorem 1.3 (p. 288).
- For the converse, construct the existential Presburger formula that defines a linear set by equating each coordinate to the corresponding coordinate of its root plus the sum of the period coordinates weighted by existentially quantified natural-number coefficients. Take the finite disjunction over the linear pieces, using a false formula for the empty union. For the effective translation from semilinear descriptions to formulas, see Ginsburg and Spanier (1966), Theorem 1.3 (p. 288).

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, the abstract and Section 1 (semilinear sets, "a.k.a. the sets definable in Presburger arithmetic").
- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, the paragraph after Theorem 3.2.24 (checking that a semilinear set is an inductive invariant reduces to Presburger arithmetic), p. 66.
- S. Ginsburg and E. H. Spanier, "Semigroups, Presburger formulas, and languages", *Pacific Journal of Mathematics* 16(2):285–296, 1966, Theorem 1.3 (p. 288): the Presburger sets of $\mathbb{N}^n$ are exactly the semilinear sets, and each description is effectively calculable from the other.
