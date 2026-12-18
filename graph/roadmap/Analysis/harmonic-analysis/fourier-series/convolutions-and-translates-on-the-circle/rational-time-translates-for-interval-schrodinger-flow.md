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
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Fourier inversion on a finite abelian group](../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, for the interval equation and its modal phases. Examples 4.2.1–4.2.2, (4.2.3)–(4.2.8), printed p. 132, give the Dirichlet and Neumann frequencies and modes; §§4.5.2–4.5.3, printed pp. 158–160, describe the even and odd periodic continuations. The main result is derived here.
