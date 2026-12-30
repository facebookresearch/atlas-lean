# Overlap bound for phase retrieval of a signal with two components

Let $\mathcal H$ be a complex Hilbert space, let $\mathcal A\colon\mathcal H\to L^2(\Omega,\mu)$ be a bounded linear operator, and let $f_1,f_2\in\mathcal H$, $f_+=f_1+f_2$ and $f_-=f_1-f_2$.

1. For all $u,v\in\mathbb C$, $\bigl||u+v|-|u-v|\bigr|\le2\min(|u|,|v|)$. Hence

$$
\bigl\||\mathcal Af_+|-|\mathcal Af_-|\bigr\|_{L^2(\Omega,\mu)}\le2\,\bigl\|\min(|\mathcal Af_1|,|\mathcal Af_2|)\bigr\|_{L^2(\Omega,\mu)} .
$$

2. The distance of $f_+$ and $f_-$ up to a phase is given by

$$
\inf_{\theta\in\mathbb R}\|f_+-e^{i\theta}f_-\|^2=2\bigl(\|f_1\|^2+\|f_2\|^2\bigr)-2\sqrt{\bigl(\|f_1\|^2-\|f_2\|^2\bigr)^2+4\bigl(\operatorname{Im}\langle f_1,f_2\rangle\bigr)^2} .
$$

In particular it is $2\min(\|f_1\|,\|f_2\|)$ if $\langle f_1,f_2\rangle$ is real.

3. Let $\langle f_1,f_2\rangle$ be real and $f_1,f_2\ne0$. If $\inf_\theta\|f_+-e^{i\theta}f_-\|\le c\,\bigl\||\mathcal Af_+|-|\mathcal Af_-|\bigr\|$ for a constant $c$, then

$$
c\,\bigl\|\min(|\mathcal Af_1|,|\mathcal Af_2|)\bigr\|_{L^2(\Omega,\mu)}\ge\min(\|f_1\|,\|f_2\|) .
$$

So the reconstruction of $f_+$ from $|\mathcal Af_+|$ is unstable if the measurements of two components of similar size hardly overlap.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)

## Proof depends on

None.

## Expansion

First compare assertion 1 with the instability results in the cited section. A good expansion adds the example of two Gaussian pulses, where the overlap is computed.

## Related topics

- [Two-pulse Gaussian STFT and its constant quotient separation](two-pulse-gaussian-stft-explicit-formula.md)

## Sources

- R. Alaifari, I. Daubechies, P. Grohs and R. Yin, *Stable phase retrieval in infinite dimensions*, Found. Comput. Math. 19 (2019), 869–900, [doi:10.1007/s10208-018-9399-7](https://doi.org/10.1007/s10208-018-9399-7), §§2–3 (not read; unverified), for the instability caused by separate components.
- The form given here and its proof are derived here.
