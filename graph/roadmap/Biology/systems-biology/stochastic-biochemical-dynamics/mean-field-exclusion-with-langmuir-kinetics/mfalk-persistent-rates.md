# Two-sided persistence condition for the MFALK

Let $n \ge 0$ and fix nonnegative [MFALK rates](mfalk-rates.md): forward and backward bond rates $\lambda_i,\gamma_i$ and attachment and detachment rates $\beta_i,\alpha_i$ at the sites. Set $\alpha_{n+1}=\beta_{n+1}=0$. The corrected persistence condition (P) holds if and only if at least one of the following holds:

- For every bond $0 \le i \le n$, **both** $\lambda_i+\beta_{i+1}>0$ and $\gamma_i+\alpha_{i+1}>0$.
- For every bond $0 \le i \le n$, $\lambda_i>0$.
- For every bond $0 \le i \le n$, $\gamma_i>0$.

For $n=0$ the only bond is $0$ and both padded site rates are zero.

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
