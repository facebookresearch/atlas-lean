# Universal sentences with two unary functions translate into BSR separation logic

Let $k \ge 2$. The formulas of separation logic $\mathsf{SL}^k$ with $k$ record fields are built from $\bot$, $\top$, $\mathsf{emp}$, $x = y$ and $x \mapsto (y_1, \dots, y_k)$ with $\wedge$, $\neg$, the separating conjunction $*$, the separating implication $-\!\!*$ and $\exists$. They are interpreted over a countable universe $U$, a store mapping variables to $U$, and a heap, a finite partial map $U \rightharpoonup U^k$; the atom $x \mapsto (y_1, \dots, y_k)$ holds when the heap is the single cell that maps the location of $x$ to those of $y_1, \dots, y_k$, the formula $\varphi_1 * \varphi_2$ holds when the heap is the union of two heaps with disjoint domains, the first satisfying $\varphi_1$ and the second $\varphi_2$, and $\varphi_1 -\!\!* \varphi_2$ holds when the union of the heap with any heap of disjoint domain that satisfies $\varphi_1$ satisfies $\varphi_2$. Its Bernays–Schönfinkel–Ramsey fragment $\mathsf{BSR}(\mathsf{SL}^k)$ consists of the sentences $\exists x_1 \dots \exists x_n\, \forall y_1 \dots \forall y_m\, \varphi$ with $\varphi$ quantifier-free.

There is an algorithm that maps every first-order sentence $\psi = \forall x\, \varphi$, where $\varphi$ is quantifier-free and built with equality from the variable $x$ and two unary function symbols, to a sentence $\tau(\psi)$ of $\mathsf{BSR}(\mathsf{SL}^k)$ such that the following are equivalent:

1. $\psi$ has a finite model;
2. $\tau(\psi)$ has a model with a finite universe;
3. $\tau(\psi)$ has a model with an infinite universe.

## Expansion

The result is derived here. A good expansion starts by comparing it with the reduction in the source at the locator below, which treats the finite and the infinite case by
two sentences. It then has pages for

- the formula $(u \mapsto (u, \dots, u)) -\!\!* \bot$, which says that $u$ is in the domain of the heap;
- the heap of a finite structure with two unary functions, and the structure of a heap whose domain is closed under the first two fields;
- the sentence $\tau(\psi)$ and its computation from $\psi$.

## Depends on

- [Prefix-vocabulary classes](../../../../../Logic/first-order-logic/undecidable-prefix-classes/prefix-vocabulary-classes.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for the notion of algorithm

## Proof depends on

None.

## Sources

- Mnacho Echenim, Radu Iosif and Nicolas Peltier, *The Bernays-Schönfinkel-Ramsey Class of Separation Logic on Arbitrary Domains*, FoSSaCS 2019, Lecture Notes in Computer Science 11425, Springer, 2019, pp. 242–259, https://doi.org/10.1007/978-3-030-17127-8_14, Section 2 for $\mathsf{SL}^k$, and the proof of Theorem 1 in Section 5.1 of arXiv:1802.00195v2 for a reduction of this kind (not read; unverified). The translation stated here is derived here.
