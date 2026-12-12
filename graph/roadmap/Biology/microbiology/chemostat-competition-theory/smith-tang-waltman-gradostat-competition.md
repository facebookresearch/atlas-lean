# Smith-Tang-Waltman competition in the n-vessel gradostat

Two microbial species competing for one nutrient in a gradostat of n vessels can coexist stably; outcomes are decided by the stability of the single-species steady states, as in a competitive system.

Consider $n \ge 2$ well-mixed vessels in series connected by flows, with nutrient supplied to the first and removed from the last, forming a nutrient gradient. With $S \in \mathbb{R}^n$, $u, v \in \mathbb{R}^n_+$ the nutrient and species concentrations, the model is $S' = \Lambda S + S^0e_1 - uf_u(S) - vf_v(S)$, $u' = \Lambda u + uf_u(S)$, $v' = \Lambda v + vf_v(S)$ (componentwise products), where $\Lambda$ is the irreducible, quasi-positive, stable flow matrix and $f_u, f_v$ are increasing Monod-type uptake functions. Conservation reduces the system to a competitive system for $(u, v)$.

**Theorem (Smith, Tang and Waltman, 1991).** Each species alone survives if and only if the principal eigenvalue $s(\Lambda + \operatorname{diag} f(z^0))$ at the washout nutrient profile $z^0 = -S^0\Lambda^{-1}e_1$ is positive, and then it converges to a unique positive steady state $E_u$ or $E_v$. If both semitrivial steady states are unstable to invasion, a positive coexistence steady state exists and attracts (with the order interval of coexistence states) all solutions with both species present; if exactly one is unstable, the other attracts all such solutions:

$$
s\bigl(\Lambda + \operatorname{diag} f_v(z^0 - \hat u)\bigr) > 0 \ \text{and} \ s\bigl(\Lambda + \operatorname{diag} f_u(z^0 - \hat v)\bigr) > 0 \implies \text{coexistence},
$$

where $\hat u, \hat v$ are the single-species steady-state densities. The nutrient gradient thus allows two competitors on one resource to coexist.

## Depends on

None.

## Proof depends on

- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)
- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Gradostat model, conservation of total nutrient and reduction to a competitive system.
2. Semitrivial steady states and their stability via principal eigenvalues of quasi-positive matrices.
3. Global outcomes by the trichotomy for competitive systems and coexistence in nutrient gradients.

## Sources

- [H. L. Smith, B. Tang and P. Waltman, *Competition in an n-vessel gradostat*, SIAM J. Appl. Math. 51 (1991), 1451-1471](https://doi.org/10.1137/0151072)
