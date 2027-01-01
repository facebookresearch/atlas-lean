# An explicit two-pulse inverse stability obstruction from Gaussian overlap

Let $A:\mathcal H\to L^2(\Omega,\mu;\mathbb C)$ be a bounded complex-linear
map on a complex Hilbert space. Take nonzero $f_1,f_2\in\mathcal H$ with
$\langle f_1,f_2\rangle$ real, and put $f_\pm=f_1\pm f_2$. Write $d_{\sim}$
for the distance up to a global phase. Suppose a finite $C\ge 0$ satisfies
the inverse Lipschitz inequality for this pair:

$$
d_{\sim}(f_+,f_-)\le C\bigl\|\,|Af_+|-|Af_-|\,\bigr\|_2.
$$

Then

$$
C\bigl\|\min(|Af_1|,|Af_2|)\bigr\|_2
\ge \min(\|f_1\|_{\mathcal H},\|f_2\|_{\mathcal H}).
$$

The minimum on the left is pointwise. If the two measurement magnitudes
have disjoint supports up to null sets, no such finite $C$ exists. No bound
on other pairs is assumed.

**Gaussian pulses.** On $\mathcal H=L^2(\mathbb R;\mathbb C)$ use the
[short-time Fourier transform](../time-frequency-representations/short-time-fourier-transform.md)
$A=V_g$ with frequency factor $e^{-2\pi i\omega t}$ and the unnormalized
window $g(t)=e^{-\pi t^2}$. Take $a\ge 0$ and
$f_1(t)=g(t-a)$, $f_2(t)=g(t+a)$, as in the
[two-pulse formula](two-pulse-gaussian-stft-explicit-formula.md), allowing
also coincident centers. Use Lebesgue measure on the line and on the
measurement plane. The squared overlap is exactly

$$
\bigl\|\min(|V_g f_1|,|V_g f_2|)\bigr\|_{L^2(\mathbb R^2)}^2
=T(a),\qquad T(a)=\int_a^\infty e^{-\pi u^2}\,du.
$$

Consequently every inverse constant for this pair satisfies

$$
C\ge B(a)=2^{-1/4}T(a)^{-1/2}.
$$

At $a=0$ the bound is $B(0)=2^{1/4}$. As $a\to\infty$,

$$
B(a)\sim 2^{-1/4}\sqrt{2\pi a}\,e^{\pi a^2/2}.
$$

The ratio of these two expressions tends to one. This is an asymptotic
for the lower bound, not a claim that the optimal inverse constant is
asymptotic to it.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md), using the inverse constant rather than its reciprocal.
- [Short-Time Fourier Transform](../time-frequency-representations/short-time-fourier-transform.md)
- [Two-pulse Gaussian STFT and its constant quotient separation](two-pulse-gaussian-stft-explicit-formula.md), for the signal and window conventions when $a>0$.
- [Asymptotic equivalence](../../asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md)

## Proof depends on

- [Exact phase separation and equality in the two-component overlap bound](exact-phase-separation-and-equality-in-the-two-component-overlap-bound.md), for the general pair estimate.
- [Moyal orthogonality relation](../time-frequency-representations/moyal-orthogonality-relation.md), for boundedness of $V_g$.
- [Gaussian-window STFT of time-frequency shifted Gaussians](../modulation-spaces-and-uncertainty/gaussian-stft-phase-space-localization.md), for the two individual magnitudes.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md) and [the Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md), for the squared overlap.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the Gaussian tail estimate with a finite upper endpoint.

## Sources

- R. Alaifari, I. Daubechies, P. Grohs and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7), §§2–3 (not read; unverified), for the instability caused by separate components.
- The form given here and its proof are derived here.
