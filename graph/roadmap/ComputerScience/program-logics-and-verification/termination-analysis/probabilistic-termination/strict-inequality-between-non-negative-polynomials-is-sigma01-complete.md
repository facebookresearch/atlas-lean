# Strict inequality between polynomials with non-negative coefficients is Σ⁰₁-complete

For any positive integer $k$, consider pairs $(P, Q)$ of multivariate polynomials in $x_1, \ldots, x_k$ with non-negative integer coefficients. The set of all such pairs $(P, Q)$ (over all $k \ge 1$) for which there exist $n_1, \ldots, n_k \in \mathbb{N}$ satisfying $P(n_1, \ldots, n_k) < Q(n_1, \ldots, n_k)$ is [$\Sigma^0_1$-complete](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md).

## Depends on

- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Expansion

- Prove that for any integer-coefficient polynomial $D(x_1, \ldots, x_k)$, writing $D(x_1, \ldots, x_k)^2 - 1 = P(x_1, \ldots, x_k) - Q(x_1, \ldots, x_k)$ with non-negative integer-coefficient polynomials $P, Q$ gives, for every $(n_1, \ldots, n_k) \in \mathbb{N}^k$, $D(n_1, \ldots, n_k) = 0$ if and only if $P(n_1, \ldots, n_k) < Q(n_1, \ldots, n_k)$ (Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), proof of Lemma 3.1, p. 2:11).
- Prove that the set of satisfiable Diophantine equations over $\mathbb{N}$ is [$\Sigma^0_1$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)-complete (via [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)) and that the set of pairs $(P, Q)$ with $P(n_1, \ldots, n_k) < Q(n_1, \ldots, n_k)$ for some tuple in $\mathbb{N}^k$ is recursively enumerable, hence in $\Sigma^0_1$ (stated without proof in Kobayashi, Dal Lago and Grellois, 2020, LMCS 16(4:2), proof of Lemma 3.1, p. 2:11).

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", [*Logical Methods in Computer Science* 16(4), Article 2, 2020, pp. 2:1–2:57](https://lmcs.episciences.org/6817/pdf) (doi:10.23638/LMCS-16(4:2)2020; published LMCS PDF SHA-256 `c676398dfb3602bdf37055c85123038508f320370d890c70226b6bb78c5920a1`): Lemma 3.1 and its proof, pp. 2:10–2:11.
