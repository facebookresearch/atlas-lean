# The periodic reproduction number and the Floquet multipliers of the infected subsystem

Let $F$ and $V$ be as in the definition of the [next-generation operator in a periodic environment](next-generation-operator-in-a-periodic-environment.md), with reproduction number $\mathcal R_0 = \rho(L)$. For $\lambda > 0$ let

$$
g(\lambda) = \rho\bigl(\Phi_{F / \lambda - V}(T)\bigr)
$$

be the spectral radius of the monodromy matrix of $\dot y = \bigl(F(t) / \lambda - V(t)\bigr) y$. No irreducibility is assumed. Then:

1. For every $\lambda > 0$, $g(\lambda) \ge 1$ if and only if $\lambda \le \mathcal R_0$.
2. If $\mathcal R_0 > 0$, then $\lambda = \mathcal R_0$ is the only positive solution of $g(\lambda) = 1$. If $\mathcal R_0 = 0$, there is no positive solution.
3. **Threshold.** $\mathcal R_0 - 1$ and $\rho(\Phi_{F - V}(T)) - 1$ have the same sign: both are positive, both are zero, or both are negative.

For constant $F$ and $V$, item 3 contains the [threshold for the linearized infected subsystem](../next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md).

## Depends on

- [Next-generation operator and reproduction number in a periodic environment](next-generation-operator-in-a-periodic-environment.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)

## Proof depends on

- [Perron eigenvector of a nonnegative matrix](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/perron-eigenvector-of-a-nonnegative-matrix.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)

## Expansion

A good expansion first finds the locators of the characterization of $\mathcal R_0$ and of the threshold in the paper of Wang and Zhao and compares the assumptions, then gives pages for:

- the nonnegativity of $\Phi_A(t)$ for $t \ge 0$ and its monotonicity in $A$, for coefficient matrices $A(t)$ with nonnegative off-diagonal entries;
- the resolvent of the next-generation operator as the solution operator of a periodic linear equation;
- the eigenfunction of $L$ obtained from a nonnegative eigenvector of the monodromy matrix.

## Sources

- W. Wang and X.-Q. Zhao, *Threshold dynamics for compartmental epidemic models in periodic environments*, J. Dynam. Differential Equations 20 (2008), 699–717, <https://doi.org/10.1007/s10884-008-9111-8> (not read; unverified), for the threshold theorem.

The proof does not use the assumptions of the paper; the main result in this form is derived here.
