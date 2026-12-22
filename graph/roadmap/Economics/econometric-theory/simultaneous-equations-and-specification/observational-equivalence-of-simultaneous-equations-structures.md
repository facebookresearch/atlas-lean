# Observational equivalence of simultaneous equations structures

**Theorem.** Let $(B, \Gamma, \Sigma)$ and $(\tilde B, \tilde\Gamma, \tilde\Sigma)$ be two structures of a linear simultaneous equations model with $G$ endogenous and $K$ exogenous variables, so that $B$ and $\tilde B$ are nonsingular $G \times G$ matrices, $\Gamma$ and $\tilde\Gamma$ are $G \times K$ matrices, and $\Sigma$ and $\tilde\Sigma$ are positive definite. The two structures are observationally equivalent if and only if there is a nonsingular $G \times G$ matrix $F$ with

$$
\tilde B = F B, \qquad \tilde \Gamma = F \Gamma, \qquad \tilde \Sigma = F \Sigma F^\top .
$$

In that case $F = \tilde B B^{-1}$.

## Depends on

- [Linear simultaneous equations model](linear-simultaneous-equations-model.md)

## Proof depends on

None.

## Expansion

- **Sufficiency.** If $F$ exists, then $-\tilde B^{-1}\tilde\Gamma = -B^{-1}F^{-1}F\Gamma = -B^{-1}\Gamma$ and $\tilde B^{-1}\tilde\Sigma\tilde B^{-\top} = B^{-1}F^{-1}F\Sigma F^\top F^{-\top}B^{-\top} = B^{-1}\Sigma B^{-\top}$, so the reduced forms coincide.
- **Necessity.** Put $F = \tilde B B^{-1}$, which is nonsingular and satisfies $\tilde B = FB$. Equality of the reduced-form coefficients $-\tilde B^{-1}\tilde\Gamma = -B^{-1}\Gamma$ gives $\tilde\Gamma = \tilde B B^{-1}\Gamma = F\Gamma$, and equality of the reduced-form covariances gives $\tilde\Sigma = \tilde B B^{-1}\Sigma B^{-\top}\tilde B^\top = F\Sigma F^\top$.

## Sources

- Tjalling C. Koopmans, "Identification Problems in Economic Model Construction", *Econometrica* 17(2):125–144, 1949, [doi:10.2307/1905689](https://doi.org/10.2307/1905689).
- Tjalling C. Koopmans, Herman Rubin and Roy B. Leipnik, "Measuring the Equation Systems of Dynamic Economics", in T. C. Koopmans (ed.), *Statistical Inference in Dynamic Economic Models*, Cowles Commission Monograph 10, Wiley, 1950, pp. 53–237.
