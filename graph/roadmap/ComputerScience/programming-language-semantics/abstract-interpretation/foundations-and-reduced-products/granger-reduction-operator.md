# Granger local reduction operator

A Granger reduction operator approximates the optimal reduced product of two abstract domains by a pair of sound componentwise tightening maps that exchange information locally without computing exact intersections in the concrete lattice.

Let $(C, \sqsubseteq)$, $(A_1, \le_1)$, and $(A_2, \le_2)$ be complete lattices with Galois connections $(\alpha_1, \gamma_1)$ and $(\alpha_2, \gamma_2)$, and let $\gamma_\times(a_1, a_2) = \gamma_1(a_1) \sqcap_C \gamma_2(a_2)$ as in the [reduced product](reduced-product-of-abstract-domains.md).

A *Granger local reduction operator* on $A_1 \times A_2$ is a pair of monotone functions $\rho_1 : A_1 \times A_2 \to A_1$ and $\rho_2 : A_1 \times A_2 \to A_2$ satisfying, for all $(a_1, a_2) \in A_1 \times A_2$,

1. **Reductiveness:** $\rho_1(a_1, a_2) \le_1 a_1$ and $\rho_2(a_1, a_2) \le_2 a_2$;
2. **Soundness:** $\gamma_1(a_1) \sqcap_C \gamma_2(a_2) \sqsubseteq \gamma_1(\rho_1(a_1, a_2))$ and $\gamma_1(a_1) \sqcap_C \gamma_2(a_2) \sqsubseteq \gamma_2(\rho_2(a_1, a_2))$.

Writing $\hat\rho(a_1, a_2) = (\rho_1(a_1, a_2),\, \rho_2(a_1, a_2))$, the *Granger local decreasing iteration* starting from $(a_1, a_2)$ is the sequence

$$
x_0 = (a_1, a_2), \qquad x_{k+1} = \hat\rho(x_k) \quad (k \in \mathbb{N}).
$$

A concrete instance pairs intervals with arithmetic congruences: tightening $[1, 6]$ by $2\mathbb{Z} + 0$ yields $[2, 6]$, and intersecting a singleton $[c, c]$ with a congruence checks divisibility and collapses to $\bot$ when inconsistent.

## Depends on

- [Reduced product of abstract domains](reduced-product-of-abstract-domains.md)

## Proof depends on

- [Reduced product of abstract domains](reduced-product-of-abstract-domains.md)

## Sources

- P. Granger, "Improving the results of static analyses of programs by local decreasing iterations", *FSTTCS 1992*, LNCS 652, Springer, 1992, pp. 68–79, Section 3, <https://doi.org/10.1007/3-540-56287-7_95>
- P. Cousot, *Principles of Abstract Interpretation*, MIT Press, 2021, Part V
