# Born Series Convergence Theorem

The Born series for a Rollnik-class potential converges at a given energy exactly when the Birman-Schwinger kernel has spectral radius below one; that radius is dominated by its zero-energy value for the potential's absolute value, and reaches one when a scaled sign-definite potential binds.

Work in units with $\hbar^2/(2m)=1$, so $H_0=-\Delta$ on $L^2(\mathbb{R}^3)$. Let $V:\mathbb{R}^3\to\mathbb{R}$ be measurable with finite Rollnik norm

$$
\|V\|_R^2=\int_{\mathbb{R}^3}\int_{\mathbb{R}^3}\frac{|V(x)|\,|V(y)|}{|x-y|^2}\,dx\,dy<\infty .
$$

Put $u=|V|^{1/2}$ and $w=\operatorname{sgn}(V)\,|V|^{1/2}$, so $V=uw$. For $\kappa\ge0$ and $k\ge0$ define the integral operators

$$
K(-\kappa^2)(x,y)=-u(x)\,\frac{e^{-\kappa|x-y|}}{4\pi|x-y|}\,w(y), \qquad K(k^2+i0)(x,y)=-u(x)\,\frac{e^{ik|x-y|}}{4\pi|x-y|}\,w(y),
$$

which are Hilbert-Schmidt with $\|K\|_{HS}\le\|V\|_R/(4\pi)$. Let $K_{|V|}(0)$ denote $K(0)$ with $w$ replaced by $u$. Since $V(G_0V)^n=w\,K^n\,u$ with $G_0=(E-H_0)^{-1}$, the Born series $\sum_{n\ge0}V(G_0V)^n$ is governed by the Neumann series $\sum_{n\ge0}K(E)^n$. Let $r(A)$ denote the spectral radius.

1. At each $E\in\{-\kappa^2\}\cup\{k^2+i0\}$, the series $\sum_{n\ge0}K(E)^n$ converges in operator norm on $L^2(\mathbb{R}^3)$ if and only if $r(K(E))<1$.

2. For every $k\ge0$ and $\kappa\ge0$, $r(K(k^2+i0))\le r(K_{|V|}(0))$ and $r(K(-\kappa^2))\le r(K_{|V|}(0))$. In particular, if $V$ has fixed sign then $r(K(E))\le r(K(0))$, so convergence at zero energy implies convergence at every real positive energy.

3. If $V\ge0$ or $V\le0$ and, for some real $\lambda$ with $0<|\lambda|\le1$ and some $\kappa\ge0$, the equation $\varphi=\lambda K(-\kappa^2)\varphi$ has a nonzero solution $\varphi\in L^2(\mathbb{R}^3)$ (a bound state of $H_0+\lambda V$ at energy $-\kappa^2$, or a zero-energy bound state or resonance when $\kappa=0$), then $r(K(0))\ge1$ and the Born series diverges at zero energy.

4. If in addition $V\in L^1(\mathbb{R}^3)$, then $r(K(k^2+i0))\to0$ as $k\to\infty$, so the Born series converges at all sufficiently high energies.

## Context

The Born series is the perturbative expansion of the T-matrix behind the Born approximation for electron-molecule and atom-molecule cross sections; this theorem says precisely when that expansion can be trusted.

## Depends on

- [Lippmann-Schwinger Scattering-State Theorem](lippmann-schwinger-equation.md)

## Proof depends on

- [Lippmann-Schwinger Scattering-State Theorem](lippmann-schwinger-equation.md)

## Expansion

Part 1 is the Neumann-series criterion for a compact operator: nonzero spectrum consists of eigenvalues, so $r\ge1$ yields an eigenvector on which $K^n$ does not tend to zero, while $r<1$ gives geometric decay by Gelfand's formula. Part 2 uses pointwise kernel domination $|K(E)(x,y)|\le K_{|V|}(0)(x,y)$, which propagates to all powers and hence to Hilbert-Schmidt norms, so Gelfand's formula gives the spectral-radius bound. Part 3 is the Birman-Schwinger principle: $\varphi=u\psi$ turns $(H_0+\lambda V)\psi=-\kappa^2\psi$ into $\varphi=\lambda K(-\kappa^2)\varphi$, giving an eigenvalue $1/\lambda$ of modulus at least one, then Part 2. Part 4 needs the high-energy decay of $K(k^2+i0)^2$ in Hilbert-Schmidt norm via oscillatory-integral estimates. Prerequisites are the Rollnik class, Hilbert-Schmidt kernel calculus, Gelfand's formula, and the Birman-Schwinger principle.

## Sources

- C. Zemach, A. Klein, The Born expansion in non-relativistic quantum theory I, Nuovo Cimento 10, 1078-1087 (1958): [doi:10.1007/BF02859570](https://doi.org/10.1007/BF02859570)
