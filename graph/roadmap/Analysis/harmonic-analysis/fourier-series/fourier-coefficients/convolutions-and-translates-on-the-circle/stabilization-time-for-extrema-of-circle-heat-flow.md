# Stabilization time for extrema of circle heat flow

Let $u(t,x)$ be heat evolution with unit diffusivity on the circle of length $2\pi$, starting from a Borel probability measure $\mu$ (atoms allowed). Write $a_j=\int e^{-ijx}\,d\mu(x)$; for $t>0$ the profile $u(t,\cdot)$ is the density relative to $dx/(2\pi)$, $u(t,x)=\sum_{j\in\mathbb Z}a_je^{-j^2t}e^{ijx}$. Fix $m\ge1$ and $0<\delta\le1$, and assume $a_j=0$ for $1\le j<m$ and $|a_m|=\delta$. The constant mode does not count. Call a profile *settled* if its only critical points on the circle are $m$ maxima and $m$ minima, all nondegenerate (a critical point $x$ is nondegenerate when $u_{xx}(t,x)\ne0$). Define $T_m(\delta)$ to be the infimum of the times $T\ge0$ for which **every** such $\mu$ is settled at **every** $t>T$.

For fixed $m$, the sharp worst-case settling time as $\delta\downarrow0$ is

$$T_m(\delta)=\frac{\log(1/\delta)+2\log((m+1)/m)}{2m+1}+O_m(\delta).$$

The bounded-error constant and the smallness threshold depend only on $m$, not on the initial measure or its higher harmonics. In fact if $t_0$ is the displayed main term, $t_0-\delta\le T_m(\delta)\le t_0+\delta$ for all sufficiently small $\delta$ depending on $m$. For $m=1$ the time to one simple peak and one simple trough is therefore $\tfrac13\log(4/\delta)+O(\delta)$. The assertion does not say every initial measure needs this long.

**Certificate for one record.** If at some $t>0$

$$\sum_{j>m} j^2 |a_j| e^{-(j^2-m^2)t}<m^2\delta,$$

then the profile has settled by $t$ and stays settled. Replacing all unknown $|a_j|$ in the tail by one gives a uniform sufficient test. The second derivative, not just the first-derivative amplitude, matters: for two harmonics $\cos(mx)+b\cos((m+1)x-\phi)$ with $b\ge0$, the smallest amplitude permitting a degenerate critical point for *some* relative phase is exactly $m^2/(m+1)^2$.

## Depends on

- [Heat kernel on the circle](heat-kernel-on-the-circle.md): convolution with this kernel gives the heat evolution of the measure.
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md)
- [Fourier coefficients of a measure on the circle](../fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): in that page's convention, $a_j=\hat\mu_{-j}$.

## Proof depends on

- [Linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): for $0\le x\le1$, $e^{-x}\le1/(1+x)\le1-x/2$, the estimate behind the upper bound $t_0+\delta$.
- [Heat evolution of a Borel probability measure on the circle](../fourier-coefficients-of-measures-on-the-circle/heat-evolution-of-a-probability-measure-on-the-circle.md): the heat evolution of $\mu$ as a smooth series, differentiated termwise; it is real with $a_{-j}=\overline{a_j}$.
- [A dominant harmonic with a small weighted tail has exactly m nondegenerate maxima and m nondegenerate minima](../../critical-points-of-a-dominant-harmonic/a-dominant-harmonic-with-a-small-weighted-tail-has-exactly-m-maxima-and-m-minima.md): applied to the normalized profile: the certificate, the uniform test and the upper bound $t_0+\delta$.
- [The two-harmonic threshold for a degenerate critical point](../../critical-points-of-a-dominant-harmonic/two-harmonic-threshold-for-a-degenerate-critical-point.md): the two-harmonic threshold.
- [Atoms at roots of unity give a late degenerate critical point of circle heat flow](../fourier-coefficients-of-measures-on-the-circle/atoms-at-roots-of-unity-give-a-late-degenerate-critical-point.md): the lower bound $t_0-\delta$.

## Expansion

- Check the Fourier series and coefficient conventions against Victor Ivrii, *Partial Differential Equations*, §4.5.5, (4.5.18)–(4.5.22), printed p. 162, and the periodic endpoint conditions against §6.1.3(c), printed p. 212.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier series and coefficient conventions; §6.1.3(c), printed p. 212, for the periodic endpoint conditions.

The main result is derived here.
