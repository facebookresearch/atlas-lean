# Globally attracting steady state of the MFALK

Let $n \ge 1$ and suppose the nonnegative rates satisfy [condition (P)](mfalk-persistent-rates.md). Assume the forward and backward rates satisfy $\lambda_i+\gamma_i>0$ on every internal bond $1 \le i < n$; this condition is vacuous when $n=1$.

The [MFALK vector field](mfalk-model.md) $F$ has a zero $e \in (0,1)^n$. It is the only zero in the closed cube $[0,1]^n$. Every solution $x$ of $\dot x=F(x)$ on $[0,\infty)$ with $x(0) \in [0,1]^n$ satisfies

$$\lim_{t\to\infty} x(t)=e.$$

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
