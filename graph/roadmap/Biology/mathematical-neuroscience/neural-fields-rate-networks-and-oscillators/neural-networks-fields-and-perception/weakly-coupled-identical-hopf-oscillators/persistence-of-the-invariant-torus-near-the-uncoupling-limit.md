# Persistence of the invariant torus near the uncoupling limit

Consider two identical oscillators in Hopf normal form with exchange-symmetric coupling,

$$\dot z_1=z_1(\lambda+i\omega+\alpha_{01}|z_1|^2)+\epsilon\,G(z_1,z_2),\qquad \dot z_2=z_2(\lambda+i\omega+\alpha_{01}|z_2|^2)+\epsilon\,G(z_2,z_1),$$

$z_j\in\mathbb C$, where $G(z,w)$ is a fixed complex linear combination of the linear monomials $z, w, \bar z, \bar w$ and of the cubic monomials in them, $\alpha_{01}=\alpha_{01R}+i\alpha_{01I}\in\mathbb C$ with $\alpha_{01R}<0$ (supercritical), $\lambda>0$, and the uncoupled oscillations have nonzero angular speed, $\omega-\lambda\alpha_{01I}/\alpha_{01R}\neq0$. Let $r=\sqrt{-\lambda/\alpha_{01R}}$, let $\mathcal T_0=\{|z_1|=|z_2|=r\}$ be the uncoupled torus, the image of the [standard torus](unit-torus.md) $\{|z_1|=|z_2|=1\}$ under scaling by $r$, and let $\mathcal S^2=\{|z_1|=r,\ z_2=0\}$ and $\mathcal S^3=\{z_1=0,\ |z_2|=r\}$ be the two coordinate limit cycles.

**Theorem.** There are $\epsilon_0>0$, maps $f_\epsilon:\mathbb C^2\to\mathbb C^2$ of class $C^1$ whose restrictions to the standard torus are [topological embeddings](is-torus-embedding.md) with injective real derivative on its tangent planes and periodic solutions $\gamma^2_\epsilon$, $\gamma^3_\epsilon$ such that:

1. for every $\epsilon\in[0,\epsilon_0]$, the torus $\mathcal T_\epsilon=f_\epsilon(\{|z_1|=|z_2|=1\})$ is invariant, Lyapunov stable and locally attracting (every point of the torus lies on a complete trajectory in it, all sufficiently nearby points admit forward solutions, and stability and attraction apply to every such solution), and $\gamma^2_\epsilon$, $\gamma^3_\epsilon$ trace two distinct hyperbolic [periodic orbits of saddle type](is-saddle-cycle.md) (Floquet multiplier $1$ simple, the other multipliers off the unit circle, at least one inside and one outside);
2. at $\epsilon=0$, $f_0$ is multiplication by $r$ on all of $\mathbb C^2$, so $\mathcal T_0$ is the uncoupled torus, and the orbits of $\gamma^2_0$, $\gamma^3_0$ are $\mathcal S^2$ and $\mathcal S^3$;
3. as $\epsilon\to0^+$, the maps $f_\epsilon$ and their full ambient real derivatives converge uniformly on the standard torus to multiplication by $r$ and its derivative, and the orbits of $\gamma^2_\epsilon$, $\gamma^3_\epsilon$ converge in Hausdorff distance to $\mathcal S^2$, $\mathcal S^3$.

The threshold $\epsilon_0$ may depend on all the fixed parameters.

## Remarks

The source's claims beyond the statement above.

- "Notice that the periodic orbits $S_1(\varphi_{20})$ fill the torus $T_0$." (Section 3.2.1)
- "The invariant 2-torus $T_0$ is the product of two periodic orbits with the same period in the uncoupled case $\epsilon=0$. Note that $T_0$ is normally hyperbolic as each periodic orbit is linearly stable and the torus is foliated with periodic orbits" (Section 3.2.1)
- "The analytic continuation when $\epsilon$ increases of the periodic orbits $S^2_\epsilon$, $S^3_\epsilon$ and the invariant torus $T_\epsilon$ provided by Lemma 1 is beyond the scope of this paper." (Section 3.2.1)
- "Notably, we find bistability between in-phase and anti-phase solutions that demonstrates the feasibility for synchronisation to act as the mechanism by which periodic inputs can be segregated (rather than via strong inhibitory coupling, as in the existing models)." (Abstract)

## Sources

- A. Pérez-Cervera, P. Ashwin, G. Huguet, T. M. Seara, J. Rankin, "The uncoupling limit of identical Hopf bifurcations with an application to perceptual bistability", Journal of Mathematical Neuroscience 9 (2019) 7, <https://doi.org/10.1186/s13408-019-0075-2>, PMCID PMC6682846. Section 2, Eqs. (1)–(3); Section 3.2.1, Eqs. (14)–(23) and Lemma 1. The source states Lemma 1, "For a fixed value of $\lambda>0$, there exists $\epsilon_0=\epsilon_0(\lambda)$ such that, for any $0\le\epsilon\le\epsilon_0$, system (3) has a stable 2-dimensional torus $T_\epsilon$ that is $C^1$-close to $T_0$", and, before it, "for $\lambda>0$ fixed and $\epsilon$ small enough, there exist periodic orbits $S^2_\epsilon$ and $S^3_\epsilon$ that are $C^1$-close to the unperturbed ones", for its rotation-equivariant truncated normal form (3); the theorem above allows any linear and cubic coupling monomials, assumes the nonzero angular speed $\omega-\lambda\alpha_{01I}/\alpha_{01R}$ (at zero angular speed the uncoupled circles consist of equilibria), and states the closeness of the saddle orbits in Hausdorff distance.
