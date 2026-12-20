# Sharp circle heat contrast at fixed relative entropy

Fix $t>0$ and use probability arclength $dm=dx/(2\pi)$ on the circle of circumference $2\pi$. From a nonnegative density $f$ with $\int f\,dm=1$, evolve by the heat equation with unit diffusivity. The temperature is $S_tf=K_t*f$, with convolution relative to $m$ and

$$K_t(x)=1+2\sum_{n\ge1}e^{-tn^2}\cos(nx).$$

The input constraint is $D(f)=\int f\log f\,dm\le H$, with natural logarithms and $0\log0=0$. It is relative entropy against **uniform probability**, not a pointwise bound on $f$. Let $V_t(H)$ be the supremum of $\max S_tf-\min S_tf$ over those densities.

Set $F(x)=K_t(x)-K_t(x-\pi)$ and $\psi(\lambda)=\log\int e^{\lambda F}\,dm$. For $0<H<\infty$ there is exactly one $\lambda>0$ with $\lambda\psi'(\lambda)-\psi(\lambda)=H$. Then

$$V_t(H)=\psi'(\lambda),\qquad f_*(x)=\exp\{\lambda F(x)-\psi(\lambda)\}.$$

The maximizing densities, up to equality almost everywhere, are precisely the rotations of $f_*$. Their maximizing and minimizing temperature observations are antipodal. For $H=0$ only the constant density one is feasible, and the contrast is zero.

**Near equality.** For a given feasible $f$ choose $x,y$ where $S_tf$ is maximal and minimal. Let $d$ be their shorter angular distance and $\Delta=V_t(H)-\operatorname{osc}(S_tf)$. At fixed $t,H>0$,

$$\pi-d\le C_{t,H}\sqrt\Delta,\qquad \|f-f_*(\cdot-x)\|_{L^1(m)}\le C'_{t,H}\sqrt\Delta.$$

No uniformity as $t$ or $H$ approaches an endpoint is asserted for these constants.

**Sharp limiting laws.** Write $M=F(0)$, $A=-F''(0)>0$, $\sigma^2=\int F^2\,dm$. For this fixed time,

$$V_t(H)=\sigma\sqrt{2H}+O_t(H^{3/2})\quad(H\downarrow0),\qquad M-V_t(H)\sim\frac{\pi A}{e}\,e^{-2H}\quad(H\to\infty).$$

In particular $M$ is the limiting contrast for arbitrarily concentrated inputs, not the contrast achieved at a finite entropy budget.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md): all differences of points and all rotations are taken modulo $2\pi$; the heat kernel $K_t$ and the temperature $S_tf$ are functions on this circle.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the near-equality clause uses the $L^1$ norm, taken against probability arclength $m$.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../partial-differential-equations/parabolic-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)
- [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md)
- [Pinsker's inequality for probability measures](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md)

## Expansion

A good expansion links:

- a page on the circle heat kernel $K_t$ and its Jacobi triple product factorization, giving that $K_t$ is positive and strictly decreasing in the distance on $[0,\pi]$;
- a page saying that the correlation $\int a(z)\,b(z-s)\,dm(z)$ of two even functions that are strictly decreasing on $[0,\pi]$ is strictly decreasing in $s\in[0,\pi]$;
- a page on the relative entropy of probability densities: nonnegativity, with equality only for equal densities;
- a page on the log-partition function $\psi$ of a bounded function: smoothness, $\psi'$ as the tilted mean and $\psi''$ as the tilted variance;
- a page on Laplace's method for $\int e^{\lambda F}\,dm$ at a nondegenerate unique maximum.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier conventions and orthogonality. The main result is derived here.
