# Rockafellar saddle points with discounting

If the Hamiltonian of a convex Lagrange problem is uniformly concave in the state and uniformly convex in the costate, with curvature large relative to the discount rate, the discounted Hamiltonian system has a unique rest point that is a global saddle point.

**Setting.** Let $H:\mathbb{R}^n\times\mathbb{R}^n\to\mathbb{R}$ be of class $C^1$, with $\rho>0$. Assume $H$ is $\alpha$-concave in $k$ and $\beta$-convex in $q$ for constants $\alpha,\beta>0$: $k\mapsto H(k,q)+\frac{\alpha}{2}\|k\|^2$ is concave for each $q$, and $q\mapsto H(k,q)-\frac{\beta}{2}\|q\|^2$ is convex for each $k$. Assume

$$
4\alpha\beta>\rho^2.
$$

The discounted Hamiltonian system is $\dot k=H_q(k,q)$, $\dot q=\rho q-H_k(k,q)$.

**Theorem (Rockafellar 1976).** The system has exactly one rest point $(\bar k,\bar q)$. For every initial state $k_0$ from which the associated convex problem of Lagrange has finite optimal value, the optimal arc exists and is unique, and the optimal arc together with its costate converges to $(\bar k,\bar q)$; solutions of the system that do not converge to the rest point are unbounded.

## Depends on

None.

## Proof depends on

- [Brock-Scheinkman global asymptotic stability](brock-scheinkman-global-stability.md)

## Expansion

- The map $\Phi(k,q)=(\rho q-H_k(k,q),\,H_q(k,q))$ satisfies $(\Phi(z)-\Phi(z'))\cdot(z-z')\ge\alpha a^2+\beta b^2-\rho ab$ with $a=\|k-k'\|$, $b=\|q-q'\|$, which is strongly positive because $4\alpha\beta>\rho^2$; a strongly monotone continuous map has a unique zero, the rest point.
- The same inequality at $z'=(\bar k,\bar q)$ is the Brock-Scheinkman condition, so bounded solutions converge and nonconvergent ones are unbounded.
- Duality for convex Lagrange problems identifies optimal arcs with bounded solutions of the system satisfying the transversality condition, and strict concavity gives uniqueness.

## Sources

- [Rockafellar, Saddle points of Hamiltonian systems in convex Lagrange problems having a nonzero discount rate (1976)](https://doi.org/10.1016/b978-0-12-163650-0.50009-9)
