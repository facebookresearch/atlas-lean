# Matano's theorem on stable spatially inhomogeneous equilibria in dumbbell-shaped domains

Convexity is essential in the Casten–Holland–Matano theorem: on dumbbell-shaped domains with a thin channel, a bistable reaction–diffusion equation with Neumann data has stable nonconstant equilibria that sit near different stable states in the two lobes.

Let $f \in C^1(\mathbb{R})$ satisfy $f(0) = f(a) = f(1) = 0$ for some $0 < a < 1$, $f < 0$ on $(0, a)$, $f > 0$ on $(a, 1)$, $f'(0) < 0$ and $f'(1) < 0$. Let $n \ge 2$, let $B_1, B_2 \subset \mathbb{R}^n$ be disjoint open balls, and for $\varepsilon > 0$ let $\Omega_\varepsilon = B_1 \cup B_2 \cup C_\varepsilon$ be a bounded domain with smooth boundary, where the channel $C_\varepsilon$ joins the balls and lies in the $\varepsilon$-neighbourhood of a fixed segment. Consider $u_t = \Delta u + f(u)$ in $\Omega_\varepsilon$ with $\partial_\nu u = 0$.

**Theorem (Matano 1979).** Under the hypotheses above there is $\varepsilon_0 > 0$ such that for every $0 < \varepsilon < \varepsilon_0$ the problem has a nonconstant equilibrium $u_\varepsilon$ that is stable in the sense of Lyapunov in $C(\overline{\Omega_\varepsilon})$, and

$$
\lim_{\varepsilon \to 0} \sup_{B_1} \lvert u_\varepsilon \rvert = 0, \qquad \lim_{\varepsilon \to 0} \sup_{B_2} \lvert u_\varepsilon - 1 \rvert = 0 .
$$

The equilibrium is obtained between ordered sub- and super-solutions that equal the stable zeros $0$ and $1$ on the two lobes, using that the channel carries little mass when $\varepsilon$ is small.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Dumbbell domains with thin channels and the bistable nonlinearity
2. Construction of ordered sub- and super-solutions adapted to the two lobes
3. Monotone iteration and stability of the extremal equilibrium between them

## Sources

- [H. Matano, *Asymptotic Behavior and Stability of Solutions of Semilinear Diffusion Equations*, Publ. RIMS Kyoto Univ. 15 (1979), 401-454](https://doi.org/10.2977/prims/1195188180)
