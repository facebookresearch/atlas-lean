# Markov path measure with a prescribed initial law

Let $E$ be a Polish space with its Borel sigma-algebra. Let $(K_t)_{t\ge 0}$ be Markov kernels on $E$, with $K_0(x,\cdot)=\delta_x$ and $K_{s+t}=K_sK_t$. Assume that for every Borel set $A\subseteq E$, the map $(t,x)\mapsto K_t(x,A)$ is Borel on $[0,\infty)\times E$. For each Borel probability measure $\nu$ on $E$, there is a unique probability measure $P_\nu$ on $E^{[0,\infty)}$ with the coordinate sigma-algebra such that at every finite increasing list $0\le t_0<\cdots<t_m$ its law is

$$ (\nu K_{t_0})(dy_0)\,K_{t_1-t_0}(y_0,dy_1)\cdots K_{t_m-t_{m-1}}(y_{m-1},dy_m), $$

where $(\nu K_t)(A)=\int K_t(x,A)\,\nu(dx)$. Its coordinate process $X$ has initial law $\nu$ and is Markov with the given kernels for $\mathcal F_t=\sigma(X_u:0\le u\le t)$. This is an assertion for a fixed $\nu$; it assumes joint Borel measurability of the transition function, not continuity in time.

## Expansion

Statement prerequisites:

- [Finite-dimensional kernel of a Markov semigroup at ordered times](finite-chain-kernel.md)

Proof prerequisites:

- [Finite Markov laws form a projective family](is-projective-measure-family-finite-law.md)
- [Kolmogorov extension theorem](../../foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)

## Proof

For a finite set of times $J$, take the times in increasing order and reindex the resulting finite product by $J$. The finite-dimensional kernel at those times is measurable as a function of the initial state. Integrate that kernel against $\nu$ to define the probability measure $\mu_J^\nu$. This integrates only finite-dimensional kernels, not a family of entire path measures. For $J\subseteq I$, point-start finite-dimensional consistency says that the restriction of the kernel at $I$ agrees with the kernel at $J$, for each starting state. Restriction commutes with integration against $\nu$, so the measures $\mu_J^\nu$ are projective.

Kolmogorov extension gives the measure on the product with its coordinate sigma-algebra. It has mass one by its one-coordinate marginal and is unique because finite cylinders form a generating pi-system. At time zero the marginal is $\nu K_0=\nu$.

For bounded Borel $f$ and $s,t\ge 0$, the finite-dimensional formula gives $\mathbb E_{P_\nu}[f(X_{t+s})\mid\mathcal F_t]=K_sf(X_t)$. Indeed, test the identity against a past cylinder and include the coordinate at $t$ in its finite list; the last kernel in the formula then integrates $f$. A monotone class argument extends from past cylinders to every event of $\mathcal F_t$. The case $s=0$ uses the identity kernel.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 4, §1, Theorem 1.1, p. 157](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658) (construction from the transition function and initial law; condition (1.5) is joint measurability in time and state).
