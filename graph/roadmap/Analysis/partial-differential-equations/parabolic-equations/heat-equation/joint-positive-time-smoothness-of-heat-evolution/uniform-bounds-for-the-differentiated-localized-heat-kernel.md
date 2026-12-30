# Uniform bounds for the differentiated localized heat kernel

Let $n\ge1$. Fix a smooth $\chi:\mathbb R^n\times(-\infty,0]\to[0,1]$ equal to $1$ on $\{(y,s):\|y\|\le3/4,\ -9/16\le s\le0\}$ and to $0$ at the points outside $\{(y,s):\|y\|\le1,\ -1\le s\le0\}$; derivatives at $s=0$ are taken from below. For a top centre $(x_0,t_0)$ with $t_0>1$, let $Q_\rho$ be the [backward cylinders](cutoffs-on-backward-heat-cylinders.md) about it and let $\eta(y,s)=\chi(y-x_0,s-t_0)$ for $0\le s\le t_0$, a cutoff for these cylinders with $r=1$. Let $K_\eta$ be the kernel of the [localized heat-kernel representation](localized-heat-kernel-representation.md),

$$
K_\eta(x,t;y,s)=\Phi(t-s,x-y)\bigl(\partial_s\eta+\Delta_y\eta\bigr)(y,s)+2\,\nabla_y\bigl[\Phi(t-s,x-y)\bigr]\cdot\nabla_y\eta(y,s)\quad(s<t),
$$

and $K_\eta=0$ for $s\ge t$, where $\Phi$ is the [heat kernel](../heat-kernel.md) of diffusivity one. Then such a $\chi$ exists, and for all integers $k,\ell\ge0$ there is a constant $C$, depending only on $n$, $k$, $\ell$ and $\chi$, such that every derivative $D_x^k\partial_t^\ell K_\eta$ of total spatial order $k$ satisfies

$$
\bigl|D_x^k\partial_t^\ell K_\eta(x,t;y,s)\bigr|\le C\qquad\bigl((x,t)\in Q_{1/2},\ (y,s)\in Q_1\bigr),
$$

for every top centre with $t_0>1$. The same formula, with $K_\eta=0$ for $s\ge t$, defines $K_\eta$ for $\|x-x_0\|<5/8$, $t_0-5/16<t<t_0+1/32$ and $(y,s)\in Q_1$. For fixed $(y,s)$ it is smooth in $(x,t)$ on this open set, also at $t=s$, and its derivatives are bounded by a constant of the same kind.

## Depends on

- [Cutoffs on backward heat cylinders](cutoffs-on-backward-heat-cylinders.md)
- [Localized heat-kernel representation of a classical solution](localized-heat-kernel-representation.md)
- [Fundamental solution of the heat equation](../heat-kernel.md)

## Proof depends on

- [Cutoffs on backward heat cylinders](cutoffs-on-backward-heat-cylinders.md), for the existence of $\chi$
- [A power is bounded by a multiple of an exponential](../../../../inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/exists-nat-pow-le-mul-exp.md), for the decay of the differentiated Gaussian as $t\downarrow s$ at positive distance $\|x-y\|$
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [the derivative criterion for one more order on an open set](../../../../calculus-in-normed-spaces/smooth-maps/derivative-criterion-on-an-open-set.md), for the smoothness at $t=s$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Armin Schikorra (lectures), Julian Scheuer (notes), *Parabolic Partial Differential Equations*, version of 23 June 2017, §1.6, proof of Theorem 1.6.1, p. 23, as background.
- The statement in this form and its proof are derived here.
