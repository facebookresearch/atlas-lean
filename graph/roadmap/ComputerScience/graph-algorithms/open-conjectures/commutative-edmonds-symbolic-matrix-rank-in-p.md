# Edmonds' problem: deterministic polynomial-time rank of a symbolic matrix

Does there exist a deterministic polynomial-time algorithm that, given rational matrices $A_1, \dots, A_m$, computes the rank of the symbolic matrix $x_1A_1 + \cdots + x_mA_m$ over the field of rational functions? Randomized algorithms solve this problem by substituting random values.

**Problem.** The input is $m \ge 1$ matrices $A_1, \dots, A_m \in \mathbb{Q}^{n \times n}$, $n \ge 1$, with entries written in binary. For indeterminates $x_1, \dots, x_m$, the symbolic matrix is $A(x) = \sum_{i=1}^{m} x_iA_i$, a matrix over the field $\mathbb{Q}(x_1, \dots, x_m)$. The output is

$$
\operatorname{rank}_{\mathbb{Q}(x)} A(x) = \max_{c \in \mathbb{Q}^m} \operatorname{rank} A(c),
$$

where the equality holds because $\mathbb{Q}$ is infinite. The decision version asks whether $\det A(x)$ is the zero polynomial; rank computation reduces to it by testing minors.

**Question.** Is there a deterministic algorithm computing $\operatorname{rank}_{\mathbb{Q}(x)} A(x)$ in time polynomial in $n$, $m$ and the total bit length of the entries? The same question is posed over other fields, where for small finite fields the rank is taken over the rational function field.

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic polynomial-time algorithm for the rank, or equivalently a deterministic polynomial-time identity test for determinants of linear matrices over $\mathbb{Q}$, which by Valiant's completeness of the determinant for algebraic branching programs covers identity testing for arithmetic formulas.
- A negative answer is out of reach of current methods, since the problem lies in $\mathsf{coRP}$ and a proof that it is not in $\mathsf{P}$ would separate $\mathsf{P}$ from $\mathsf{coRP}$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Edmonds raised the problem in connection with matchings and matroid intersection; the bipartite perfect matching test is the special case of the Edmonds matrix ([Edmonds' theorem and the randomized bipartite matching test](../../randomized-algorithms/algebraic-perfect-matching-tests/edmonds-matrix-theorem.md)). Lovász observed that evaluating $A(c)$ at random points of a large enough set computes the rank with high probability. Kabanets and Impagliazzo prove that a deterministic polynomial-time identity test for arithmetic circuits would imply circuit lower bounds, either $\mathsf{NEXP} \not\subseteq \mathsf{P}/\mathsf{poly}$ or a superpolynomial lower bound for the permanent. The noncommutative analogue, where the $x_i$ do not commute, is in deterministic polynomial time by Garg, Gurvits, Oliveira and Wigderson over $\mathbb{Q}$ and by Ivanyos, Qiao and Subrahmanyam over arbitrary fields. Special cases solvable deterministically include matrices spanned by rank-one matrices and those arising from linear matroid intersection.

## Sources

- J. Edmonds, "Systems of distinct representatives and linear algebra", Journal of Research of the National Bureau of Standards 71B (1967) 241–245.
- L. Lovász, "On determinants, matchings, and random algorithms", Fundamentals of Computation Theory (FCT 1979), Akademie-Verlag, 565–574.
- V. Kabanets and R. Impagliazzo, "Derandomizing polynomial identity tests means proving circuit lower bounds", Computational Complexity 13 (2004) 1–46, [doi:10.1007/s00037-004-0182-6](https://doi.org/10.1007/s00037-004-0182-6).
- A. Garg, L. Gurvits, R. Oliveira and A. Wigderson, "A deterministic polynomial time algorithm for non-commutative rational identity testing", Proceedings of the 57th IEEE Symposium on Foundations of Computer Science (2016); [arXiv:1511.03730v2](https://arxiv.org/abs/1511.03730v2).
- G. Ivanyos, Y. Qiao and K. V. Subrahmanyam, "Constructive non-commutative rank computation is in deterministic polynomial time", Computational Complexity 27 (2018); [arXiv:1512.03531v6](https://arxiv.org/abs/1512.03531v6).
