# MFALK contraction after arbitrarily small overshoot

Let $n \ge 1$ and suppose the nonnegative rates satisfy [condition (P)](mfalk-persistent-rates.md). Assume the forward and backward rates satisfy $\lambda_i+\gamma_i>0$ on every internal bond $1 \le i < n$; there are no such bonds when $n=1$.

For every $\varepsilon>0$ there is $\ell=\ell(\varepsilon)>0$ such that any two solutions $x,y$ of the [MFALK equations](mfalk-model.md) on $[0,\infty)$ with $x(0),y(0) \in [0,1]^n$ satisfy, for every $t \ge 0$,

$$\|x(t)-y(t)\|_1 \le (1+\varepsilon)e^{-\ell t}\|x(0)-y(0)\|_1,\qquad \|z\|_1=\sum_{i=1}^n |z_i|.$$

## Sources

- Zarai Y, Margaliot M, Tuller T, "A deterministic mathematical model for bidirectional excluded flow with Langmuir kinetics", PLoS One (2017), Section 1, Eqs. (1)–(3); Section 2, Propositions 1–3 and Corollary 1, <https://doi.org/10.1371/journal.pone.0182178>, PMCID PMC5568237.
