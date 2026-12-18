# Calugareanu-White-Fuller Ribbon Theorem Lk = Tw + Wr

For a closed ribbon in three-space, the linking number of its two edges equals the total twist of the ribbon plus the writhe of its axis, $\mathrm{Lk} = \mathrm{Tw} + \mathrm{Wr}$; twist and writhe are real numbers while their sum is an integer isotopy invariant.

Let $L > 0$ and let $\mathbf{r} : \mathbb{R}/L\mathbb{Z} \to \mathbb{R}^3$ be a smooth embedding parametrized by arc length, with unit tangent $\mathbf{T} = \mathbf{r}'$, so the axis $C = \mathbf{r}(\mathbb{R}/L\mathbb{Z})$ is a simple closed curve. Let $\mathbf{U} : \mathbb{R}/L\mathbb{Z} \to \mathbb{R}^3$ be a smooth field of unit vectors with $\mathbf{U}(s) \cdot \mathbf{T}(s) = 0$ for all $s$. There is $\varepsilon_0 > 0$ such that for every $0 < \varepsilon < \varepsilon_0$ the curve $C_\varepsilon$ parametrized by $\mathbf{r} + \varepsilon \mathbf{U}$ is a simple closed curve disjoint from $C$. For disjoint oriented closed curves $A$ and $B$ the Gauss linking number is

$$
\mathrm{Lk}(A,B) = \frac{1}{4\pi} \oint_A \oint_B \frac{(\mathbf{a} - \mathbf{b}) \cdot (d\mathbf{a} \times d\mathbf{b})}{|\mathbf{a} - \mathbf{b}|^3},
$$

an integer. Define the twist and the writhe by

$$
\mathrm{Tw} = \frac{1}{2\pi} \int_0^L \big(\mathbf{T}(s) \times \mathbf{U}(s)\big) \cdot \mathbf{U}'(s)\, ds, \qquad \mathrm{Wr}(C) = \frac{1}{4\pi} \int_0^L \!\! \int_0^L \frac{\big(\mathbf{r}(s) - \mathbf{r}(t)\big) \cdot \big(\mathbf{T}(s) \times \mathbf{T}(t)\big)}{|\mathbf{r}(s) - \mathbf{r}(t)|^3}\, ds\, dt,
$$

where the writhe integrand is bounded on the complement of the diagonal $s = t$, so the double integral converges absolutely.

**Theorem.** For every $0 < \varepsilon < \varepsilon_0$, with $C$ and $C_\varepsilon$ oriented by increasing $s$,

$$
\mathrm{Lk}(C, C_\varepsilon) = \mathrm{Tw} + \mathrm{Wr}(C).
$$

The left side is an integer independent of $\varepsilon$ and invariant under isotopies of the ribbon through ribbons of the same kind, whereas $\mathrm{Tw}$ and $\mathrm{Wr}(C)$ separately need not be integers.

## Context

This identity is the basic conservation law of DNA supercoiling: for covalently closed duplex DNA the linking number is fixed, so a change in helical twist must be compensated by writhe. It also governs the geometry of ribbon-like macrocycles and polymer strands.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write $\mathrm{Lk}(C, C_\varepsilon)$ as the Gauss integral over the torus $(\mathbb{R}/L\mathbb{Z})^2$ for the pair $\mathbf{r}(s)$ and $\mathbf{r}(t) + \varepsilon \mathbf{U}(t)$. Away from a shrinking neighborhood of the diagonal the integrand converges as $\varepsilon \to 0$ to the writhe integrand, giving $\mathrm{Wr}(C)$ in the limit. In a band $|s - t| < \delta$ a Taylor expansion and the rescaling $t - s = \varepsilon \tau$ show that the contribution converges to $\frac{1}{2\pi} \int (\mathbf{T} \times \mathbf{U}) \cdot \mathbf{U}'\, ds$, the rotation of $\mathbf{U}$ about $\mathbf{T}$. Since the left side is integer valued and continuous in $\varepsilon$, it is constant, which yields the identity. Prerequisites are the integrality and isotopy invariance of the Gauss linking integral (degree of the Gauss map), boundedness of the writhe integrand near the diagonal for curves of class at least $C^2$, existence of a tubular neighborhood giving $\varepsilon_0$, and dominated convergence estimates for the near-diagonal band.

## Sources

- [J. H. White, Self-linking and the Gauss integral in higher dimensions, American Journal of Mathematics 91 (1969) 693-728](https://doi.org/10.2307/2373348)
- [F. B. Fuller, The writhing number of a space curve, Proceedings of the National Academy of Sciences USA 68 (1971) 815-819](https://doi.org/10.1073/pnas.68.4.815)
