# Finite-Temperature String Method and Isocommittor Surfaces

Restricting the committor variational principle to functions of collective variables gives an elliptic problem in collective-variable space with weight $e^{-\beta F}$ and diffusion tensor $M$, and the stationary curves of the collective-variable string are exactly the minimum free energy paths, along which $M\nabla F$ is tangent.

Let $\rho=Z^{-1}e^{-\beta V}$ be a probability density on $\mathbb R^d$ as in [Variational Characterization of the Committor](committor-dirichlet-variational.md). Let $\theta\in C^\infty(\mathbb R^d,\mathbb R^n)$, $1\le n\le d$, be a submersion (its Jacobian $D\theta(x)$ has rank $n$ for all $x$) with $\int|D\theta|^2\rho dx<\infty$. Then the law of $\theta(X)$ for $X\sim\rho$ has a density on the open set $U=\theta(\mathbb R^d)$, written $e^{-\beta F(z)}$, and we define the $n\times n$ tensor $M(z)=\mathbb E_\rho[D\theta D\theta^{\mathsf T}\mid\theta(X)=z]$.

(i) For every $f\in C^1(U)$,

$$
\int_{\mathbb R^d}|\nabla(f\circ\theta)|^2\rho dx=\int_U\nabla f(z)\cdot M(z)\nabla f(z)e^{-\beta F(z)}dz .
$$

Hence, if $A=\theta^{-1}(A_\theta)$ and $B=\theta^{-1}(B_\theta)$ for disjoint closed $A_\theta,B_\theta\subset\mathbb R^n$ satisfying the hypotheses of the variational page, then for every $f\in C^1(U)$ with finite energy, $f=0$ on $A_\theta\cap U$ and $f=1$ on $B_\theta\cap U$, the rate satisfies $\beta k_{AB}\le\int_U\nabla f\cdot M\nabla fe^{-\beta F}dz$. A minimizer $f^\star$ of the right side over this class that is $C^2$ solves $\nabla_z\cdot(e^{-\beta F}M\nabla_zf^\star)=0$ in $U\setminus(A_\theta\cup B_\theta)$, and $f^\star\circ\theta$ is the best committor approximation among functions of $\theta$.

(ii) Assume $F\in C^2(U)$ and $M\in C^1(U)$ with $M(z)$ symmetric positive definite. Let $z:[0,1]\to U$ be a piecewise $C^1$ curve through finitely many critical points of $F$, with critical points as endpoints, evolved by the collective-variable string dynamics

$$
\partial_tz=-\big(M(z)\nabla F(z)\big)^\perp+\lambda\hat\tau,
$$

with $\perp$ the projection orthogonal to the unit tangent $\hat\tau$ and $\lambda$ a reparametrization multiplier. The curve is stationary if and only if $M\nabla F$ is parallel to $\hat\tau$ wherever $\nabla F\ne0$, that is, if and only if it is a minimum free energy path: critical points of $F$ joined by orbits of $\dot z=-M(z)\nabla F(z)$.

## Context

The finite-temperature string method locates reaction channels at physical temperature by working with free energies in a few collective variables. Its fixed point, the minimum free energy path in the metric given by the diffusion tensor, is used with planes orthogonal to the path as approximate isocommittor surfaces when the committor is close to a function of the collective variables that is locally planar near the path.

## Depends on

- [Variational Characterization of the Committor](committor-dirichlet-variational.md)

## Proof depends on

- [Variational Characterization of the Committor](committor-dirichlet-variational.md)

## Expansion

Part (i) is the chain rule $\nabla(f\circ\theta)=D\theta^{\mathsf T}\nabla f(\theta)$ combined with the disintegration of $\rho dx$ along the fibres of $\theta$ (coarea formula), which converts the integral of $\nabla f\cdot D\theta D\theta^{\mathsf T}\nabla f$ into the conditional expectation defining $M$ weighted by the density $e^{-\beta F}$. The bound on $k_{AB}$ is the variational principle applied to the admissible trial function $f\circ\theta$, and the Euler-Lagrange equation follows by varying $f$ by compactly supported test functions. Part (ii) is the observation that the normal velocity vanishes exactly when $M\nabla F$ is tangent, using that $M\nabla F=0$ iff $\nabla F=0$ because $M$ is positive definite. Prerequisites: the coarea formula and disintegration along submersion fibres, conditional expectations as regular conditional distributions, and the variational principle for weighted energies in collective-variable space.

## Sources

- W. E, W. Ren, E. Vanden-Eijnden, Finite temperature string method for the study of rare events, J. Phys. Chem. B 109 (2005) 6688-6693. [doi:10.1021/jp0455430](https://doi.org/10.1021/jp0455430)
- L. Maragliano, A. Fischer, E. Vanden-Eijnden, G. Ciccotti, String method in collective variables: Minimum free energy paths and isocommittor surfaces, J. Chem. Phys. 125 (2006) 024106. [doi:10.1063/1.2212942](https://doi.org/10.1063/1.2212942)
