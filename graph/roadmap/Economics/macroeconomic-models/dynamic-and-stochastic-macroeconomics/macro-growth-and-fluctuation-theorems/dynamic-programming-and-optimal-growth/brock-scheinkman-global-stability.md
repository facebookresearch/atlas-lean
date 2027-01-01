# Brock-Scheinkman global asymptotic stability

For discounted concave control problems, a curvature condition on the Hamiltonian relative to the discount rate makes the cross product of state and costate deviations a Lyapunov function, so the optimal steady state is unique and attracts every optimal path that stays, with its costate, in a compact subset of the domain.

**Setting.** Let $K\subseteq\mathbb{R}^n$ be open and convex, and consider $\max\int_0^\infty e^{-\rho t}W(k,\dot k)\,dt$ with $\rho>0$, $W$ concave. The Hamiltonian $H(k,q)=\sup_z\{W(k,z)+q\cdot z\}$ is concave in $k$, convex in $q$, and assumed of class $C^1$ on $K\times\mathbb{R}^n$. Optimal paths satisfy the modified Hamiltonian dynamics

$$
\dot k=H_q(k,q),\qquad \dot q=\rho q-H_k(k,q).
$$

Let $(\bar k,\bar q)$ be a rest point. The Brock-Scheinkman condition is that for all $(k,q)\in K\times\mathbb{R}^n$ with $(k,q)\ne(\bar k,\bar q)$,

$$
(q-\bar q)\cdot H_q(k,q)+(k-\bar k)\cdot\big(\rho q-H_k(k,q)\big)>0.
$$

**Theorem (Brock and Scheinkman 1976).** Under this condition $(\bar k,\bar q)$ is the only rest point, and every solution $(k(t),q(t))$ of the dynamics that remains in a compact subset of $K\times\mathbb{R}^n$ for $t\ge0$, including any optimal state–costate path with compact closure in that domain, converges to $(\bar k,\bar q)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Set $L(t)=(q(t)-\bar q)\cdot(k(t)-\bar k)$; along solutions $\dot L$ equals the left side of the condition, so $L$ is strictly increasing off the rest point.
- A second rest point would make the left side vanish there, contradicting strict positivity, so the rest point is unique.
- On a compact positively invariant set, $L$ is bounded and nondecreasing, so by LaSalle's invariance principle the omega-limit set lies where $\dot L=0$, namely at $(\bar k,\bar q)$.

## Sources

- [Brock and Scheinkman, Global asymptotic stability of optimal control systems with applications to the theory of economic growth, Journal of Economic Theory 12 (1976)](https://doi.org/10.1016/0022-0531(76)90031-4)
