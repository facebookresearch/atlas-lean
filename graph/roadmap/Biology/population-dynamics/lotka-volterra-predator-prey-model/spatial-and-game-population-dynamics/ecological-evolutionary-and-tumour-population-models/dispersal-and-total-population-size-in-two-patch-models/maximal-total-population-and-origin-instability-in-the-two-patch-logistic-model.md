# Maximal total population and origin instability in the two-patch logistic model

**Model.** After rescaling patch 1 to unit growth rate and carrying capacity, two logistic subpopulations coupled by symmetric dispersal at rate $D\ge0$ satisfy

$$\dot x_1=x_1(1-x_1)+D(x_2-x_1),\qquad \dot x_2=rx_2\Big(1-\frac{x_2}k\Big)+D(x_1-x_2),$$

with relative growth rate $r>0$ and relative carrying capacity $k>0$ of patch 2.

**Theorem (global dynamics).** There are no periodic orbits, and a coexistence equilibrium $P_3=(\bar x_1(D),\bar x_2(D))$ in the open first quadrant is globally asymptotically stable there. If $D<r/(1+r)$ the origin is a repeller and infinitely many heteroclinic orbits join it to $P_3$; if $D>r/(1+r)$ the origin is a saddle and there is a unique heteroclinic connection (its unstable manifold) from the origin to $P_3$.

**Theorem (bound on the total population).** Assume $k\ne1$ (for $k=1$, $(1,1)$ is an equilibrium for every $D$, so $\Omega\equiv1+k$). The total equilibrium population $\Omega(D)=\bar x_1(D)+\bar x_2(D)$ satisfies the bound

$$\Omega(D)\le\Omega^*=\frac12\Big(\sqrt{1+\tfrac{r^2+1}{r}k+k^2}+(1+k)\Big),$$

where $\Omega^*$ is the supremum of $\bar x_1+\bar x_2$ along the curve of equilibria continued to all real $D$; with $k^*(r)=r(3+r)/(1+3r)$, it is attained at some $D^*\in\mathbb R$ (possibly negative) when $k\ne k^*(r)$, and only in the limit $D\to\infty$ when $k=k^*(r)$ (Remark 5); so $\Omega^*$ is a supremum and need not be a value of $\Omega$ on $D\ge0$ (for $r=2$, $k=1/2$, $\Omega$ decreases from $\Omega(0)=1.5$ while $\Omega^*\approx1.541$).

For which $(r,k)$ dispersal raises or lowers $\Omega$ is the classification of [Response of total population size to dispersal in the two-patch logistic model](dispersal-response-of-total-size-in-the-logistic-two-patch-model.md), which this page does not restate: take $r_A=K_A=1$, $r_B=r$, $K_B=k$ and $\delta=D$ when $k>1$, and exchange the patches first, $(r,k,D)\mapsto(1/r,1/k,D/r)$, when $k<1$.

## Expansion

The Jacobian at the origin is $\begin{pmatrix}1-D&D\\D&r-D\end{pmatrix}$, whose determinant $(1-D)(r-D)-D^2=r-D(1+r)$ changes sign at $D=r/(1+r)$: below this threshold both eigenvalues are positive and orbits leave the origin almost parallel to the axes, so a small population can stay near one axis (one patch nearly empty) for a long time; above it, the origin becomes a saddle, orbits are funnelled onto its one-dimensional unstable manifold, which runs through the interior, and both patches grow together. Under demographic noise this makes stochastic extinction of a subpopulation less likely, so stronger dispersal increases metapopulation resilience even when it lowers the equilibrium total. The bound $\Omega^*$ comes from eliminating $D$ between the equilibrium equations, giving an explicit curve of equilibria parametrized by $\bar x_1$, and maximizing $\bar x_1+\bar x_2$ along it; in the linked classification the threshold $\kappa=(r_A+3r_B)/(r_B+3r_A)$ becomes $(1+3r)/(r+3)$, and its condition $r_B/K_B\ge\kappa\,r_A/K_A$ reads $k\le k^*(r)=r(3+r)/(1+3r)$, the threshold of the source's Corollary 4.5.

**Differences from the source.** Theorem 4.4 prints the bound together with "Moreover, this bound is sharp: There exist $D^{*}$ for which $\Omega(D^{*})=\Omega^{*}$." The maximizer is found on the whole ellipse of equilibria, and the proof of Corollary 4.5 gives $D^*=(x_1^2-x_1)/(x_2-x_1)$ at the maximizing point, which is negative when numerator and denominator have opposite signs; on the curve $k=k^*(r)$ the denominator vanishes and no finite $D^*$ exists (the source's Remark 5: $D^*\to\infty$; for $r=2$, $k=10/7$ the maximizing point is $(1.25,1.25)$ and $\Omega^*=2.5=\lim_{D\to\infty}\Omega(D)$). So the page states the bound for $D\ge0$ but claims the value $\Omega^*$ only along the continued curve; the example $r=2$, $k=1/2$ shows the bound is not attained on $D\ge0$ there. The page also does not restate Corollary 4.5, which prints that "if $r<1$ and $k^{*}(r)<k<1$ then $\Omega'(D)>0$ for $D>0$. In any other case, $\Omega(D)<1+k$ if $D>0$", omitting the mirror case $r>1$, $1<k<k^*(r)$ (for $r=2$, $k=1.2$ one has $\Omega(0)=2.2<\Omega(1)\approx2.234<\Omega(50)\approx2.250$); that case is scenario 1 of the linked classification.

## Sources

- Marc Jorba-Cuscó, Ruth I. Oliva-Zúniga, Josep Sardanyés and Daniel Pérez-Palau, "Optimal dispersal and diffusion-enhanced robustness in two-patch metapopulations: origin’s saddle-source nature matters", Theory in Biosciences 143 (2024), 79–95, <https://doi.org/10.1007/s12064-023-00411-2>; numbering as in arXiv:2308.01364: Section 2 (model and Theorem 2.4) and Section 4 (Theorem 4.4, Corollary 4.5).
