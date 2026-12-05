# Bounds and asymptotic airborne fraction under multi-reservoir impulse response

Under a linear multi-reservoir carbon-cycle impulse response, the cumulative airborne fraction always lies between $a_0$ and $1$, decays to $a_0$ under constant emissions, and converges to the strictly higher Laplace-transform limit $r\int_0^\infty e^{-ru} G(u)\,du \in (a_0, 1)$ under exponentially growing emissions.

Let $G(t) = a_0 + \sum_{i=1}^m a_i e^{-t/\tau_i}$ be a [multi-reservoir carbon impulse response function](multi-reservoir-carbon-impulse-response.md) ($a_0 \ge 0$, $a_i, \tau_i > 0$, $a_0 + \sum_{i=1}^m a_i = 1$). For any continuous nonnegative emission trajectory $E : [0, \infty) \to [0, \infty)$ with positive cumulative emissions $I(T) = \int_0^T E(s)\,ds > 0$, define the **cumulative airborne fraction** $\mathrm{AF}(T) = \Delta C_A(T) / I(T)$.

**Universal bounds.** Because $a_0 \le G(u) \le 1$ for all $u \ge 0$ and $E(s) \ge 0$, every trajectory satisfies $a_0 \le \mathrm{AF}(T) \le 1$.

**Constant emissions.** If $E(s) \equiv E_0 > 0$, then for every $T > 0$,

$$
\mathrm{AF}(T) = a_0 + \sum_{i=1}^m a_i\,\frac{\tau_i}{T}\!\left(1 - e^{-T/\tau_i}\right),
$$

which is strictly decreasing on $(0, \infty)$ with $\lim_{T \to \infty} \mathrm{AF}(T) = a_0$.

**Exponentially growing emissions.** If $E(s) = E_0 e^{r s}$ with $E_0, r > 0$, then $I(T) = (E_0/r)(e^{rT} - 1)$ and the airborne fraction converges as $T \to \infty$ to the Laplace-transform limit

$$
\mathrm{AF}_\infty(r) = \lim_{T \to \infty} \mathrm{AF}(T) = a_0 + \sum_{i=1}^m a_i\,\frac{r\tau_i}{1 + r\tau_i} = r\int_0^\infty e^{-ru} G(u)\,du \in (a_0, 1),
$$

which is strictly increasing in the emission growth rate $r > 0$.

## Depends on

- [Linear multi-reservoir carbon-cycle impulse response function](multi-reservoir-carbon-impulse-response.md)

## Proof depends on

- [Linear multi-reservoir carbon-cycle impulse response function](multi-reservoir-carbon-impulse-response.md)

## Sources

- F. Joos et al., *Carbon dioxide and climate impulse response functions for the computation of greenhouse gas metrics: a multi-model analysis*, Atmos. Chem. Phys. 13(5) (2013), 2793–2825, Section 2, [DOI:10.5194/acp-13-2793-2013](https://doi.org/10.5194/acp-13-2793-2013).
- M. R. Raupach, *The exponential eigenmodes of the carbon–climate system, and their implications for ratios of responses to forcings*, Earth Syst. Dyn. 4(1) (2013), 31–49, Section 2, [DOI:10.5194/esd-4-31-2013](https://doi.org/10.5194/esd-4-31-2013).
