# Almost-sure termination of order-2 probabilistic recursion schemes is undecidable

Whether a probabilistic higher-order recursion scheme of order $2$ terminates with probability $1$ is undecidable; the set of almost surely terminating order-2 schemes is even $\Pi^0_1$-hard. At order $1$ the problem is decidable, as the paper notes via recursive Markov chains, so order $2$ is the threshold.

**Theorem (Kobayashi, Dal Lago and Grellois).**

1. The set $\{ \mathcal{G} : \mathcal{G} \text{ is an order-2 pHORS with } \mathcal{P}(\mathcal{G}) = 1 \}$ is $\Pi^0_1$-hard; in particular almost-sure termination of order-2 pHORS is undecidable.
2. For every rational $r \in (0, 1]$, the sets $\{ \mathcal{G} \text{ of order } 2 : \mathcal{P}(\mathcal{G}) \ge r \}$ and $\{ \mathcal{G} \text{ of order } 2 : \mathcal{P}(\mathcal{G}) = r \}$ are $\Pi^0_1$-hard, so deciding $\mathcal{P}(\mathcal{G}) \ge r$ or $\mathcal{P}(\mathcal{G}) = r$ is undecidable.

The scheme is part of the input; the order is fixed at $2$. For $r = 0$ both sets are decidable, and for every rational $r \in [0, 1]$ the set of schemes with $\mathcal{P}(\mathcal{G}) > r$ is recursively enumerable, because termination probabilities can be approximated from below.

## Depends on

- [Probabilistic higher-order recursion schemes](phors-scheme.md)
- [Order of a probabilistic higher-order recursion scheme](phors-order.md)
- [Termination probability of a probabilistic higher-order recursion scheme](phors-termination-probability.md)
- [Almost-sure termination of a probabilistic higher-order recursion scheme](phors-almost-sure-termination.md)
- [The arithmetical class Πₙ](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Strict inequality between polynomials with non-negative coefficients is Σ⁰₁-complete](strict-inequality-between-non-negative-polynomials-is-sigma01-complete.md)
- [An order-2 recursion scheme fails to terminate almost surely exactly when one polynomial falls below another](an-order-2-scheme-fails-almost-sure-termination-exactly-when-p-is-below-q.md)

## Expansion

From Hilbert's tenth problem: whether $P(\vec{x}) < Q(\vec{x})$ for some $\vec{x} \in \mathbb{N}^k$, for polynomials $P, Q$ with non-negative integer coefficients, is $\Sigma^0_1$-complete (write $D^2 - 1 = P - Q$ for an integer polynomial $D$). From $P$ and $Q$ the proof builds an order-2 scheme that enumerates the tuples $\vec{x}$ and, using probabilistic choices to compare $P(\vec{x})$ with $Q(\vec{x})$, fails to terminate almost surely exactly when $P(\vec{x}) < Q(\vec{x})$ for some $\vec{x}$; an order-3 construction is given first and then lowered to order $2$. Part 2 follows by adding a start rule $S' = S \oplus_r \Omega$, which multiplies the termination probability by $r$. A good expansion links pages for the $\Sigma^0_1$-completeness of the existence of $\vec{x}$ with $P(\vec{x}) < Q(\vec{x})$, which follows from the linked theorem, and for the order-3 construction and its lowering to order $2$.

- Prove that complementing the [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)-complete set of [Strict inequality between polynomials with non-negative coefficients is Σ⁰₁-complete](strict-inequality-between-non-negative-polynomials-is-sigma01-complete.md) makes the set of pairs $(P, Q)$ with $P(n_1, \ldots, n_k) \ge Q(n_1, \ldots, n_k)$ for all $n_1, \ldots, n_k \in \mathbb{N}$ $\Pi^0_1$-complete, so the reduction of [An order-2 recursion scheme fails to terminate almost surely exactly when one polynomial falls below another](an-order-2-scheme-fails-almost-sure-termination-exactly-when-p-is-below-q.md) yields $\Pi^0_1$-hardness of $\{\mathcal{G} : \mathcal{P}(\mathcal{G}) = 1\}$ (Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), proof of Theorem 3.2, p. 2:14).
- Prove that replacing the start symbol $S$ of an order-$2$ scheme $\mathcal{G}$ by a fresh start symbol $S'$ with rule $S' = S \oplus_r \Omega$ for a rational $r \in (0, 1]$ gives $\mathcal{P}(\mathcal{G}') \ge r \iff \mathcal{P}(\mathcal{G}') = r \iff \mathcal{P}(\mathcal{G}) = 1$ (stated without proof in Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), proof of Theorem 3.3, p. 2:15).

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Theorem 3.2 (part 1), Theorem 3.3 (part 2), Lemma 3.1 (the Diophantine form) and Remark 3.4 (the r.e. and decidable cases) of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", [*Logical Methods in Computer Science* 16(4), Article 2, 2020, pp. 2:1–2:57](https://lmcs.episciences.org/6817/pdf) (doi:10.23638/LMCS-16(4:2)2020; published LMCS PDF SHA-256 `c676398dfb3602bdf37055c85123038508f320370d890c70226b6bb78c5920a1`): Lemma 3.1 (pp. 2:10–2:11), Section 3.2 (pp. 2:13–2:15), Theorem 3.2 (p. 2:14), Theorem 3.3 (pp. 2:14–2:15).
