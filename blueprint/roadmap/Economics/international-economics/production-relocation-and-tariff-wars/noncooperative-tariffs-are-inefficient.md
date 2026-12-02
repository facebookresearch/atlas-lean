# Noncooperative tariffs are inefficient in Ossa's two-country model

In [Ossa's two-country model](ossa-two-country-model.md):

**Theorem.** If $(t_{21}, t_{12})$ is Pareto efficient, then $t_{21} = 0$ or $t_{12} = 0$. Consequently the noncooperative equilibrium $(\bar t, \bar t)$ of [maximum protection](maximum-protection-nash-equilibrium.md) is not Pareto efficient.

**Proof.** Let $(t_{21}, t_{12})$ have $t_{21}, t_{12} > 0$. By the [equilibrium price indices](equilibrium-price-indices.md), $G_1$ and $G_2$ are given by explicit formulas in which every denominator is positive, so they are $C^1$ functions of $(t_{21}, t_{12})$ on an open set containing $(0, \infty)^2$, with $\tau_{ij} = 1 + t_{ij}$ and

$$\frac{\partial G_1}{\partial t_{21}} = -\frac{(\theta\tau_{21}\theta\tau_{12})^{-\sigma}\theta\tau_{12}}{1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}}\,\theta G_1 < 0, \qquad \frac{\partial G_1}{\partial t_{12}} = \frac{[1 - (\theta\tau_{21})^{1-\sigma}](\theta\tau_{12})^{-\sigma}}{[1 - (\theta\tau_{12})^{1-\sigma}][1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}]}\,\theta G_1 > 0,$$

$$\frac{\partial G_2}{\partial t_{21}} = \frac{[1 - (\theta\tau_{12})^{1-\sigma}](\theta\tau_{21})^{-\sigma}}{[1 - (\theta\tau_{21})^{1-\sigma}][1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}]}\,\theta G_2, \qquad \frac{\partial G_2}{\partial t_{12}} = -\frac{(\theta\tau_{21}\theta\tau_{12})^{-\sigma}\theta\tau_{21}}{1 - (\theta\tau_{21}\theta\tau_{12})^{1-\sigma}}\,\theta G_2,$$

which together give

$$\frac{\partial G_2}{\partial t_{12}} - \frac{\partial G_2}{\partial t_{21}}\,\frac{\partial G_1/\partial t_{12}}{\partial G_1/\partial t_{21}} = \frac{G_2}{\tau_{12}} > 0.$$

Apply the [implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md) to $F(s, r) = G_1(r, s) - G_1(t_{21}, t_{12})$ at $(s, r) = (t_{12}, t_{21})$, where $D_rF = \partial G_1/\partial t_{21} \ne 0$: there are an open interval $A \ni t_{12}$ and a $C^1$ map $\varphi$ on $A$ with $\varphi(t_{12}) = t_{21}$ and $G_1(\varphi(s), s) = G_1(t_{21}, t_{12})$ for $s \in A$, and

$$\varphi'(s) = -(\partial G_1/\partial t_{12})/(\partial G_1/\partial t_{21})$$

evaluated at $(\varphi(s), s)$. Let $h(s) = G_2(\varphi(s), s)$. By the chain rule and the identity above, applied at each point $(\varphi(s), s)$ with $\varphi(s), s > 0$, $h'(s) = G_2(\varphi(s), s)/(1 + s) > 0$. Shrinking $A$ to an interval inside $(0, \infty)$, $\varphi > 0$ on $A$, and $\varphi' > 0$ on $A$ because $\partial G_1/\partial t_{12} > 0 > \partial G_1/\partial t_{21}$ at points with positive coordinates. Take $s \in A$ with $s < t_{12}$. The [mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md), applied to $\varphi$ and to $h$ on $[s, t_{12}]$, gives $0 < \varphi(s) < t_{21} \le \bar t$ and $h(s) < h(t_{12})$. So the admissible pair $(\varphi(s), s)$ keeps $G_1$, hence country $1$'s welfare, exactly unchanged and strictly lowers $G_2$, raising country $2$'s welfare: $(t_{21}, t_{12})$ is not Pareto efficient. Since $\bar t > 0$, the noncooperative equilibrium $(\bar t, \bar t)$ is such a pair.

The source's proof (Appendix A.2) makes the same computation along the first-order direction that keeps $G_1$ fixed; the implicit function theorem turns it into an exact tariff path.

## Depends on

- [Ossa's two-country model of tariffs with production relocation](ossa-two-country-model.md)
- [Noncooperative tariffs are maximal in Ossa's two-country model](maximum-protection-nash-equilibrium.md)

## Proof depends on

- [Equilibrium price indices in Ossa's two-country model](equilibrium-price-indices.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [The chain rule for gradients](../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-comp.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- R. Ossa, "A “new trade” theory of GATT/WTO negotiations", *Journal of Political Economy* 119(1):122–152, 2011, <https://doi.org/10.1086/659371>: Section II.A.4, Lemma 2 and Proposition 1, and Appendix A.2, the proof of Lemma 2 (the page states the part of Lemma 2 that the proof's computation establishes, every efficient pair having a zero tariff, which is the part Proposition 1 uses). (Read in the published version.)
