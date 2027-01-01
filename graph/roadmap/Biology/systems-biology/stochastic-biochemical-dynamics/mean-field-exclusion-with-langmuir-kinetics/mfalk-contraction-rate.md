# The MFALK contraction exponent

Let $n \ge 1$ and fix nonnegative [MFALK rates](mfalk-rates.md), with $\alpha_i,\beta_i$ the detachment and attachment rates and $\lambda_i,\gamma_i$ the forward and backward rates. At each site $i$ let $c_i$ be the total exchange rate with the environment, including reservoir exchange at each end:

$$c_i=\alpha_i+\beta_i+\mathbf{1}_{i=1}(\lambda_0+\gamma_0)+\mathbf{1}_{i=n}(\lambda_n+\gamma_n),\qquad 1 \le i \le n.$$

Each indicator is $1$ when its subscript holds and $0$ otherwise. The contraction exponent is

$$\eta=\max_{1 \le i \le n}(-c_i).$$

For $n=1$ both reservoirs contribute, so $\eta=-(\alpha_1+\beta_1+\lambda_0+\gamma_0+\lambda_1+\gamma_1)$.

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
