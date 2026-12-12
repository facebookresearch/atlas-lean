# Hamel-Nadirashvili theorem on entire solutions of the Fisher-KPP equation beyond traveling fronts

Beyond planar traveling fronts, the Fisher–KPP equation in $\mathbb{R}^N$ has an infinite-dimensional family of entire solutions with values in $(0, 1)$, obtained from interactions of planar fronts with speeds above the minimal speed.

Let $f \in C^2([0, 1])$ with $f(0) = f(1) = 0$, $f'(0) > 0$, $f'(1) < 0$, $f > 0$ on $(0, 1)$ and $f(s) \le f'(0)s$, let $c^* = 2\sqrt{f'(0)}$, and consider $u_t = \Delta u + f(u)$ in $\mathbb{R}^N$. An entire solution is a classical solution defined for all $(t, x) \in \mathbb{R} \times \mathbb{R}^N$. Let $\mathcal{M}$ be the set of nonzero finite nonnegative Borel measures on $(c^*, \infty) \times S^{N-1}$ with compact support.

**Theorem (Hamel–Nadirashvili 2001).** Under the hypotheses above there is an injective map $\mu \mapsto u_\mu$ from $\mathcal{M}$ to entire solutions with $0 < u_\mu < 1$, such that for every $\mu$

$$
u_\mu(t, x) \to 0 \ (t \to -\infty), \qquad u_\mu(t, x) \to 1 \ (t \to +\infty), \qquad \text{locally uniformly in } x \in \mathbb{R}^N .
$$

For a Dirac measure at $(c, e)$ the solution is the planar front of speed $c$ in direction $e$; general measures superpose exponential tails of fronts, so planar fronts are far from the only eternal solutions.

## Depends on

None.

## Proof depends on

- [Kolmogorov–Petrovsky–Piskunov: fronts exist at every speed $c \ge 2\sqrt{rD}$](../../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-of-le.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Entire solutions, planar fronts and their exponential tails
2. Construction from superposed tails by sub- and super-solutions
3. Injectivity of the parametrization by measures on speeds and directions

## Sources

- [F. Hamel and N. Nadirashvili, *Travelling Fronts and Entire Solutions of the Fisher-KPP Equation in ℝ^N*, Arch. Ration. Mech. Anal. 157 (2001), 91-163](https://doi.org/10.1007/PL00004238)
