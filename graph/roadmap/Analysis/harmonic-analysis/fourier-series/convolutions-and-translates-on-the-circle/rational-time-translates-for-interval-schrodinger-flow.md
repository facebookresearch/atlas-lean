# Finite sums of translates for interval Schrödinger flow at rational times

Fix $L,\kappa>0$ and let $U(t)$ be the $L^2(0,L;\mathbb C)$ evolution for $u_t=i\kappa u_{xx}$, with homogeneous Dirichlet conditions at both ends or homogeneous Neumann conditions at both ends. Write $F$ for the odd (Dirichlet) or even (Neumann) extension of the initial datum $f$ to the circle of length $2L$. Set $T=2L^2/(\kappa\pi)$. For integers $p$ and $q\ge1$, the solution at time $pT/q$ is a finite sum of translates of $F$, restricted back to $0<x<L$:

$$
 U(pT/q)f(x)=\sum_{r=0}^{q-1} c_r F(x-2Lr/q),\qquad
 c_r=\frac1q\sum_{j=0}^{q-1}\exp\!\left(\frac{2\pi i}{q}(jr-pj^2)\right).
$$

These are $L^2$ equalities; no endpoint values of the initial datum are required. In particular $U(T)f=f$. With $Rf(x)=f(L-x)$ and $\sigma=-1$ for Dirichlet or $+1$ for Neumann, the half-period and quarter-period formulas are

$$
 U(T/2)f=\sigma Rf,\qquad U(T/4)f=\frac{1-i}{2}f+\sigma\frac{1+i}{2}Rf.
$$

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md): rescaling the angle by $\pi/L$ identifies the doubled interval with the circle. The extension is $F(x)=f(x)$ for $0<x<L$ and $F(-x)=\sigma f(x)$, repeated with period $2L$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): extension and translation act on equivalence classes modulo Lebesgue null sets. No pointwise trace or differentiability hypothesis is imposed on $f$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaling the interval gives the complete sine modes $\sin(n\pi x/L)$, $n\ge1$; completeness passes from real to complex data by taking real and imaginary parts. The cosine modes with $n\ge0$ are also complete: if $h$ is orthogonal to them, $H(x)=\int_0^x h(y)\,dy$ vanishes at both endpoints (use $n=0$), and integration by parts gives $\int_0^L H(x)\sin(n\pi x/L)\,dx=(L/(n\pi))\int_0^L h(x)\cos(n\pi x/L)\,dx=0$ for $n\ge1$. Sine completeness gives $H=0$, hence $h=0$. On either system the interval evolution multiplies mode $n$ by $\exp[-it\kappa(n\pi/L)^2]$. Odd or even extension makes it a combination of the two circle characters of indices $n$ and $-n$, with the same multiplier on both.
- [Fourier inversion on a finite abelian group](../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md): at $t=pT/q$ the multiplier is $m_n=e^{-2\pi ipn^2/q}$, periodic in the integer $n$ modulo $q$. Translation by $2Lr/q$ in the displayed direction multiplies the $n$th character by $e^{-2\pi inr/q}$. Substituting $c_r$ and summing over $r$ leaves only $j\equiv n\pmod q$, by the finite geometric sum; the multiplier is exactly $m_n$. The identity therefore holds on the interval modes and their finite sums. The modal evolution is unitary; extension multiplies norms by $\sqrt2$, each circle translation is an isometry, and restriction is bounded. Density gives the equality on all initial data. At $T/2$ the multiplier $(-1)^n$ is the shift $F(x-L)=\sigma f(L-x)$. At $T/4$ the multiplier is one for even $n$ and $-i$ for odd $n$, hence equals $(1-i)/2+(1+i)(-1)^n/2$. This proves the quarter-period formula with the appropriate reflection sign.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=224), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, for the interval equation and its modal phases. Examples 4.2.1–4.2.2, (4.2.3)–(4.2.8), printed p. 132, give the Dirichlet and Neumann frequencies and modes; §§4.5.2–4.5.3, printed pp. 158–160, describe the even and odd periodic continuations. The finite translation formula at rational times and the reflected half- and quarter-period expressions are deductions here from those inputs.
