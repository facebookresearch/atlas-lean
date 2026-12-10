# Moments of the neutral frequency spectrum under changing population size

Let $\theta > 0$ and let $\rho$ be a continuous positive function on $[0, \infty)$, and put $I(t) = \int_0^t ds/\rho(s)$. Let $\mu_n$ be the [moments](moment-equations-for-the-frequency-spectrum.md) $\mu_n(t) = \int_0^1 x^{n+1}(1 - x) f(x, t)\, dx$ of the frequency spectrum $f$ of the neutral Wright–Fisher diffusion ($S = 0$) with relative population size $\rho(t)$, started from derived alleles with intensity $h(y)\,dy$, and let $\mu_n(0) = \int_0^1 x^{n+1}(1 - x) h(x)\, dx$, assumed finite. Then for $t > 0$

$$\mu_0(t) = \mu_0(0)\, e^{-I(t)} + \frac{\theta}{2}\, \frac{\int_0^t e^{I(s)}\, ds}{e^{I(t)}}$$

and, for every $n \ge 1$,

$$\mu_n(t) = \mu_n(0) \exp\Bigl(-\binom{n + 2}{2} I(t)\Bigr) + \binom{n + 1}{2}\, \frac{\int_0^t \rho(s)^{-1}\, \mu_{n-1}(s) \exp\bigl(\binom{n + 2}{2} I(s)\bigr)\, ds}{\exp\bigl(\binom{n + 2}{2} I(t)\bigr)}.$$

If moreover $\int_0^\infty dt/\rho(t) < \infty$, then the expected total heterozygosity summed over all loci, $2\mu_0(t) = \int_0^1 2x(1 - x) f(x, t)\, dx$, satisfies $2\mu_0(t)/(\theta t) \to 1$ as $t \to \infty$, whatever the initial spectrum.

## Depends on

- [Forward equation and influx boundary condition for the allele frequency spectrum](forward-equation-for-the-frequency-spectrum.md)
- [Moment equations for the Wright–Fisher frequency spectrum under changing population size](moment-equations-for-the-frequency-spectrum.md)

## Proof depends on

- [Moment equations for the Wright–Fisher frequency spectrum under changing population size](moment-equations-for-the-frequency-spectrum.md)

## Proof sketch

For $S = 0$ the [moment equations](moment-equations-for-the-frequency-spectrum.md) form a lower triangular linear system, which the source solves one equation at a time: (36) for $\mu_0$ and, given $\mu_{n-1}$, (37) for $\mu_n$ (Section 5). It states the asymptotic of $2\mu_0$ in the paragraph after (37), as a conclusion drawn from these equations.

## Remarks

The source states no condition on $\rho$ or on the initial spectrum; the continuity of $\rho$ and the finiteness of $\mu_n(0)$ are added hypotheses.

## Expansion

Derived on this page, not stated in the source:

- When $\int_0^\infty dt/\rho(t) < \infty$, $I(t)$ increases to a finite limit, so the first term of $\mu_0(t)$ stays bounded and $\int_0^t e^{I(s)}\, ds / e^{I(t)}$ is asymptotic to $t$, which gives $2\mu_0(t)/(\theta t) \to 1$.
- When $\rho$ is continuous, the integrands of (36) and (37) are continuous, so the $\mu_n$ are continuously differentiable and the moment equations hold at every $t > 0$.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, Section 5, (36), (37) and the paragraph after (37). Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
