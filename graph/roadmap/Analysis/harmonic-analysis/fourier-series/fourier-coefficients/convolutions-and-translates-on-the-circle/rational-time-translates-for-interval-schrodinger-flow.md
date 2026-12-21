# Finite sums of translates for interval Schrödinger flow at rational times

Fix $L,\kappa>0$ and let $U(t)$ be the $L^2(0,L;\mathbb C)$ evolution for $u_t=i\kappa u_{xx}$, with homogeneous Dirichlet conditions at both ends or homogeneous Neumann conditions at both ends. That is, $U(t)$ multiplies the mode $\sin(n\pi x/L)$, $n\ge1$ (Dirichlet), or $\cos(n\pi x/L)$, $n\ge0$ (Neumann), by $\exp(-i\kappa(n\pi/L)^2t)$. Write $F$ for the odd (Dirichlet) or even (Neumann) extension of the initial datum $f$ to the circle of length $2L$. Set $T=2L^2/(\kappa\pi)$. For integers $p$ and $q\ge1$, the solution at time $pT/q$ is a finite sum of translates of $F$, restricted back to $0<x<L$:

$$
 U(pT/q)f(x)=\sum_{r=0}^{q-1} c_r F(x-2Lr/q),\qquad
 c_r=\frac1q\sum_{j=0}^{q-1}\exp\!\left(\frac{2\pi i}{q}(jr-pj^2)\right).
$$

These are $L^2$ equalities; no endpoint values of the initial datum are required. In particular $U(T)f=f$. With $Rf(x)=f(L-x)$ and $\sigma=-1$ for Dirichlet or $+1$ for Neumann, the half-period and quarter-period formulas are

$$
 U(T/2)f=\sigma Rf,\qquad U(T/4)f=\frac{1-i}{2}f+\sigma\frac{1+i}{2}Rf.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)

## Expansion

A good expansion links:

- [The sine Hilbert basis of $L^2([0, 1])$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md), rescaled to $(0,L)$, for the Dirichlet modes;
- the cosines $\cos(n\pi x/L)$, $n\ge0$, form an orthogonal basis of $L^2(0,L)$ (no page yet);
- the odd and even extensions of $\sin(n\pi x/L)$ and $\cos(n\pi x/L)$ to the circle of length $2L$, and their expansion in the characters $e^{in\pi x/L}$ (no page yet);
- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md), on $\mathbb Z/q\mathbb Z$, for the coefficients $c_r$;
- the action of the reflection $Rf(x)=f(L-x)$ on the modes, $\sigma R\varphi_n=(-1)^n\varphi_n$ (no page yet).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, for the interval equation and its modal phases. Examples 4.2.1–4.2.2, (4.2.3)–(4.2.8), printed p. 132, give the Dirichlet and Neumann frequencies and modes; §§4.5.2–4.5.3, printed pp. 158–160, describe the even and odd periodic continuations.

- M. Taylor, *The Schrödinger equation on spheres*, Pacific J. Math. 209 (2003), §2, (2.1)–(2.4), p. 146. Taylor expresses the rational-time kernel on the circle as a finite sum of point masses with Gauss-sum coefficients. In the convention here take $m=-p$, $n=q$ and use the circle coordinate $πx/L$.

The passage to odd and even extensions for the Dirichlet and Neumann intervals, and the specializations to $q=1,2,4$, are derived here.
