# Optimal decay prefactors for pulsed circle transport

Fix an attenuation factor $0<r<1$ and an arc $I=[0,\delta)$ of length $0<\delta<1$ on $\mathbb T=\mathbb R/\mathbb Z$. With normalized arclength, consider the sampled propagation operator on $L^2(\mathbb T)$

$$ (Tf)(x)=r^{\mathbf1_I(x)} f(x+\alpha). $$

Thus the profile undergoes constant-speed transport between unit-time samples and is multiplied by $r$ on the gate at the end of each step. The shift is written for the **profile**, not for the forward trajectory. The origin of the gate is immaterial by translation. Set $N_0=0$ and $N_n(x)=\sum_{j=0}^{n-1}\mathbf1_I(x+j\alpha)$, $m_n=\operatorname*{ess\,inf}_x N_n(x)$. The norm is $\|T^n\|=r^{m_n}$.

For irrational $\alpha$, the limiting log norm per step is $\delta\log r$. But a finite prefactor at that very exponent,

$$ C_*:=\sup_{n\ge0}r^{-n\delta}\|T^n\|<\infty, $$

exists **exactly when** $\delta=k\alpha\pmod 1$ for an integer $k$. In the other cases the normalized norms are unbounded along a subsequence, though each strictly slower exponential decay rate has a uniform bound.

In the finite case the integer $k$ is unique and nonzero. Put $s=\operatorname{sgn}k$ and take the integer index set $J=\{1,\ldots,k\}$ for $k>0$, or $J=\{k+1,\ldots,0\}$ for $k<0$. With fractional part $\{u\}=u-\lfloor u\rfloor$, define

$$ H(x)=s\sum_{j\in J}\{x-j\alpha\},\qquad H_l=s\sum_{j\in J}\{(l-j)\alpha\}\quad(l\in J). $$

The exact least prefactor and a bounded, invertible conjugating multiplier are

$$ C_*=r^{-B},\qquad B=1+\max_{l\in J}H_l-\min_{l\in J}H_l,\qquad T=r^\delta M_{r^H}R_\alpha M_{r^H}^{-1}, $$

where $R_\alpha f(x)=f(x+\alpha)$ and $M_w f=wf$. The condition number of this multiplier is $C_*$; in particular no bounded similarity to this constant-attenuation rotation can have smaller condition number.

For rational $\alpha=p/q$ in lowest terms ($q=1$ allowed), set $a=\lfloor q\delta\rfloor/q$. The log norm per step tends to $a\log r$ and the exact least prefactor at that rate is

$$ \sup_{n\ge0} r^{-na}\|T^n\|=r^{-\max_{0\le j<q}(ja-m_j)}. $$

Each $m_j$ in this formula is a finite endpoint computation. Uniform exponential decay holds precisely when $q\delta\ge1$. Below threshold there are nonzero profiles with no norm loss at any step. These statements are for the norm rather than its square.

## Depends on

- [Multiplication operator on $L^2$](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

- [Norm of an L² multiplication operator with measurable multiplier](../../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Weyl's equidistribution criterion](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md)

## Related topics

- [Kesten's theorem on intervals of bounded remainder](../../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/bounded-remainder-sets/bounded-remainder-interval-length-holds.md)

## Expansion

A good expansion links:

- the condition number $\|A\|\,\|A^{-1}\|$ of a bounded invertible operator (a definition page);
- [essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md), for the essential infimum $m_n$ and the essential oscillation of $H$;
- the rotation $R_\alpha$ as a unitary operator on $L^2(\mathbb T)$, from translation invariance of normalized arclength;
- density of the positive orbit $\{n\alpha \bmod 1: n\ge1\}$ in $\mathbb T$ for irrational $\alpha$;
- the effect of the rotation on Fourier coefficients: $\widehat{f\circ R}(k)=e^{2\pi ik\alpha}\hat f(k)$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=38), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.1.2, (2.1.4)–(2.1.5), printed p. 28, for the setting used here: the constant-speed transport equation moves initial data by translation between pulses. The main result is derived here.
