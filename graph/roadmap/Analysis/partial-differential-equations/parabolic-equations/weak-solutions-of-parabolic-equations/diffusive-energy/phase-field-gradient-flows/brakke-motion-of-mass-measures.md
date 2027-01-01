# Brakke motion of mass measures

Let $n\ge 2$, $k=n-1$, and let $(\mu_t)_{t\ge 0}$ be a family of nonnegative Radon measures on $\mathbb R^n$. For a nonnegative twice continuously differentiable compactly supported function $\phi$ on $\mathbb R^n$, write $A=\{x:\phi(x)>0\}$. Write $\llcorner$ for restriction of a measure and $\mathcal H^k$ for $k$-dimensional Hausdorff measure. To evaluate the Brakke variation $\mathcal B(\mu,\phi)$ of a nonnegative Radon measure $\mu$, first require $\mu\llcorner A$ to be $k$-rectifiable. This means $\mu\llcorner A=\theta\,\mathcal H^k\llcorner X$, where $X\subset A$ is $\mathcal H^k$-measurable, $\theta\colon X\to(0,\infty)$ is $\mathcal H^k$-measurable, and all of $X$ except an $\mathcal H^k$-null subset is covered by countably many Lipschitz images of subsets of $\mathbb R^k$. For $\mu$-almost every $x\in A$, let $L_x\subset\mathbb R^n$ be the $k$-dimensional linear subspace giving the approximate tangent plane: the rescaled measures $r^{-k}(z\mapsto (z-x)/r)_\#(\mu\llcorner A)$ converge as $r\downarrow0$ to a positive multiple of $\mathcal H^k\llcorner L_x$, where $\#$ denotes pushforward and convergence is against compactly supported continuous test functions. Write $P_{L_x}$ and $P_{L_x^\perp}$ for orthogonal projection onto that plane and its orthogonal complement. Require that the first variation on $A$ have a density $-H$ with respect to $\mu$, meaning that $H\colon A\to\mathbb R^n$ is locally $\mu$-integrable and every continuously differentiable vector field $Y$ compactly supported in $A$ satisfies

$$
\int_A \operatorname{tr}(P_{L_x}DY(x))\,d\mu(x)=-\int_A H(x)\cdot Y(x)\,d\mu(x).
$$

If rectifiability or this first-variation condition fails, or if $\int_A\phi|H|^2\,d\mu=\infty$, set $\mathcal B(\mu,\phi)=-\infty$. Otherwise set

$$
\mathcal B(\mu,\phi)=\int_A\left(-\phi|H|^2+\nabla\phi\cdot P_{L_x^\perp}H\right)d\mu.
$$

The family is a Brakke motion if for every such $\phi$ and every $t\ge 0$,

$$
\limsup_{\substack{h\to 0,\ h\ne 0 \\ t+h\ge 0}}\frac{\int\phi\,d\mu_{t+h}-\int\phi\,d\mu_t}{h}\le \mathcal B(\mu_t,\phi).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Ilmanen, "Convergence of the Allen–Cahn equation to Brakke's motion by mean curvature", Journal of Differential Geometry 38(2) (1993), 417–461, doi:10.4310/jdg/1214454300, Sections 1.6–1.9, pp. 424–426.
