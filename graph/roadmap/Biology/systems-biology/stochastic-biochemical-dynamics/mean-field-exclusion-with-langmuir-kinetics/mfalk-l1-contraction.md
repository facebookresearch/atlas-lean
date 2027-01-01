# ℓ₁ contraction of the MFALK

Let $n \ge 1$ and fix arbitrary nonnegative [MFALK rates](mfalk-rates.md). Let $x,y$ solve the [MFALK equations](mfalk-model.md) on $[0,\infty)$ with $x(0),y(0) \in [0,1]^n$. The [exponent](mfalk-contraction-rate.md) $\eta$ is the maximum over sites of minus the total environmental exchange rate at that site, counting both reservoirs at the same site when $n=1$. Then $\eta \le 0$ and, for every $t \ge 0$,

$$\|x(t)-y(t)\|_1 \le e^{\eta t}\|x(0)-y(0)\|_1,\qquad \|z\|_1=\sum_{i=1}^n |z_i|.$$

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
