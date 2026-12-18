# Jacquez-Simon qualitative theory of compartmental systems

A linear compartmental system has a nonsingular matrix exactly when it has no traps; then every solution decays exponentially to zero without input and converges to $-A^{-1}u$ under constant input, while with traps material accumulates in them.

Let $\dot x=Ax+u$ be a linear compartmental system on $n$ compartments, with $A$ a compartmental matrix and $u\ge0$ a constant input, and call a nonempty set of compartments a trap if there is no transfer from it to compartments outside it and no elimination from it to the environment.

**Theorem (Jacquez and Simon, 1993).** Under the hypotheses above

$$
\det A\ne0\iff\text{the system has no trap}.
$$

In that case all eigenvalues of $A$ have negative real part, every solution with $u=0$ tends to $0$ exponentially, and with constant $u$ every solution converges to the nonnegative equilibrium $-A^{-1}u$. If traps exist, solutions with $u=0$ converge to a limit supported on the traps.

## Depends on

None.

## Proof depends on

- [Hearon's spectral theorems for linear compartmental systems](hearon-spectral-theorems-for-compartmental-systems.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Graph of a compartmental system, its strongly connected components and traps
2. Nonsingularity of the compartmental matrix if and only if there is no trap, via diagonal dominance
3. Asymptotics of linear systems with and without traps and the qualitative properties of nonlinear compartmental systems

## Sources

- [J. A. Jacquez and C. P. Simon, *Qualitative theory of compartmental systems*, SIAM Rev. 35 (1993), 43-79](https://doi.org/10.1137/1035003)
