# Boundary histograms from extremal disc temperatures

An unknown probability law on $[0,1]$ describes the values of a measurable boundary temperature under uniform probability arclength on the unit circle. At each labeled real radius $0<r<1$, observe the largest and smallest Poisson temperatures at $r$ among **all boundary profiles having that law**. These are rearrangements in the sense of equimeasurability, not just rotations of one fixed profile. Both extrema are attained, simultaneously in radius, by putting the hottest values respectively nearest to and farthest from angle zero. The experiment recovers the boundary law, not the original angular ordering.

Put $h=\log((1+r)/(1-r))$. Join the upper reading at $r$ to a curve $E(h)$ for $h>0$ and the lower reading at $r$ to $E(-h)$. With the common central value, this gives a smooth function on the line. Let $d(t)=\Pr\{\text{temperature}>t\}$ and for a uniform threshold $t\in(0,1)$ put

$$X(t)=-\log\tan\big(\pi d(t)/2\big),$$

with values $-\infty$ at $d=1$ and $+\infty$ at $d=0$. Denote by $\lambda$ the **finite part** of its law, restricted to real $X$. If $a,b$ are the essential minimum and maximum temperatures, then

$$E(-\infty)=a,\qquad E(+\infty)=b,\qquad E'=k*\lambda,\qquad k(x)=\frac{1}{\pi\cosh x}.$$

The masses of the threshold law at $-\infty,+\infty$ are $a,1-b$. They are not in general the masses of the temperature law at $0,1$. Range and inversion: a real function $E$ on $\mathbb R$ is the joined curve of some law if and only if it is locally absolutely continuous with $E'\in L^1(\mathbb R)$, has limits $0\le a=E(-\infty)\le b=E(+\infty)\le1$, and $G(\xi)=\cosh(\pi\xi/2)\,\widehat{E'}(\xi)$, where $\widehat g(\xi)=\int e^{-i\xi x}g(x)\,dx$, is positive definite with $G(0)=b-a$. The law is then unique, and $G$ is the Fourier transform $\int e^{-i\xi x}\,d\lambda(x)$ of $\lambda$. This holds even for constants or laws with atoms. For exact uniqueness, the upper envelope on **any nonempty open interval** of positive radii already suffices.

There is a conditional stability statement for the more informative data consisting of **both differentiated envelopes** over the whole signed line. Fix $s>0$ and $M>0$, and consider the admissible records whose $\lambda$ has a density $f$ with $\|f\|_{H^s(\mathbb R)}\le M$, where $\|f\|_{H^s}^2=\frac1{2\pi}\int(1+\xi^2)^s|\widehat f(\xi)|^2\,d\xi$. *Upper bound:* there are a constant $C_s$ and, for each $\delta>0$, a map $\mathcal R_{\delta,M}:L^2(\mathbb R)\to L^2(\mathbb R)$ such that, once $\delta/M$ is small enough, $\|\mathcal R_{\delta,M}(g)-f\|_{L^2}\le C_sM[\log(M/\delta)]^{-s}$ for every such record and every $g\in L^2(\mathbb R)$ with $\|g-E'\|_{L^2}\le\delta$. *Lower bound:* there is $c>0$, depending only on $s$ and $M$, such that for all small $\delta>0$ and every map $\mathcal R:L^2(\mathbb R)\to L^2(\mathbb R)$, the supremum of $\|\mathcal R(g)-f\|_{L^2}$ over such records and such $g$ is at least $c[\log(1/\delta)]^{-s}$, even when the records are restricted to smooth, strictly positive threshold densities with fixed endpoint masses. This is a rate for the transformed threshold density, not a bound from continuation of an upper envelope observed on a short interval.

## Depends on

- [Poisson Integral](../poisson-integral-formula-on-a-disc/poisson-integral.md)
- [Harmonic measure](is-harmonic-measure.md)
- [The Fourier Sobolev space $H^s(\mathbb R^n)$](../../function-spaces/fourier-sobolev-spaces/sobolev-space-of-real-order.md)

## Proof depends on

- [Fourier transforms determine finite signed measures](../../../MeasureTheory/measures/signed-measure-fourier-uniqueness/eq-of-integral-exp-eq.md)
- [Identity theorem for agreement on a sequence](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-agreement-on-a-sequence.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Bochner's theorem](../../../Probability/characteristic-functions/bochner-s-theorem/bochner.md)

## Expansion

A good expansion links:

- among boundary sets of given arclength the centred arc maximizes, and the antipodal arc minimizes, the Poisson integral at a point on the radius through the centre, and the layer-cake reduction of profiles with a given law to these sets;
- the arc integral $\frac2\pi\arctan\big(e^h\tan(\pi v/2)\big)$ of the Poisson kernel over a centred arc of normalized length $v$;
- the layer-cake form $E(y)=a+\int B(y-x)\,d\lambda(x)$ with $B(y)=\frac2\pi\arctan e^y$, and $E'=k*\lambda$;
- the Fourier transform $\int e^{-i\xi x}/\cosh x\,dx=\pi/\cosh(\pi\xi/2)$;
- a nondecreasing function on $(0,1)$ is determined almost everywhere by its law (quantile functions);
- the truncated Fourier inversion of the multiplier $1/\cosh(\pi\xi/2)$ on an $H^s$ ball, and the two-point lower bound for its worst-case error.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=238), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.2, (6.4.13)–(6.4.14), printed pp. 228–229, for the Poisson representation on a disc and its explicit kernel.
- The main result is derived here.
