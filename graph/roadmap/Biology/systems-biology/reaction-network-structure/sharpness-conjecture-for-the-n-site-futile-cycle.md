# Sharpness conjecture for the n-site futile cycle

**Conjecture.** For every integer $n\ge 1$, there is a choice of $6n$ positive real rate constants and three positive real conserved totals for which the sequential distributive phosphorylation cycle has exactly $2n-1$ distinct positive steady states.

The cycle has substrate forms $S_0,\ldots,S_n$, a kinase $E$, a phosphatase $F$ and their substrate complexes. Its reactions, with one mass-action rate constant per directed arrow, are

$$S_i+E\rightleftharpoons ES_i\to S_{i+1}+E,\qquad S_{i+1}+F\rightleftharpoons FS_{i+1}\to S_i+F\qquad(0\le i<n).$$

Write $[X]$ for the concentration of species $X$. The totals of kinase, phosphatase and substrate, respectively, are

$$[E]+\sum_{i=0}^{n-1}[ES_i],\qquad [F]+\sum_{i=0}^{n-1}[FS_{i+1}],\qquad \sum_{i=0}^n[S_i]+\sum_{i=0}^{n-1}\bigl([ES_i]+[FS_{i+1}]\bigr).$$

The rates and totals may depend on $n$ but must be common to all the states counted for that $n$. Count full concentration vectors with every entry strictly positive, all derivatives zero and the prescribed totals. The count concerns equilibria, not how many of them can store a signal stably.

## Remarks

The source's claims beyond the statement above.

Feliu, Kaihnsa, de Wolff and Yürük (§1, pp. 2025–2026) reported in 2023 that attainment of the [upper bound](../chemical-reaction-network-theory/multisite-phosphorylation/at-most-2n-1-steady-states-in-the-n-site-futile-cycle.md) had been established only through $n=4$. Flockerzi, Holstein and Conradi (2014 preprint, abstract and §1, pp. 1–2) credit the bound to Wang and Sontag and report examples with five steady states at three sites and seven at four. These are historical reports, not a statement of the conjecture's current status.

## Depends on

- [Reaction rates](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/rates.md)
- [Positive steady states with prescribed totals](../chemical-reaction-network-theory/multisite-phosphorylation/futile-cycle-steady-states/positive-steady-states.md)

## Proof depends on

- [Free-enzyme parametrization of phosphorylation steady states](free-enzyme-parametrization-of-phosphorylation-steady-states.md)
- [Upper bound for the n-site futile cycle](../chemical-reaction-network-theory/multisite-phosphorylation/at-most-2n-1-steady-states-in-the-n-site-futile-cycle.md)

## Sources

- E. Feliu, N. Kaihnsa, T. de Wolff and O. Yürük, [Parameter Region for Multistationarity in n-Site Phosphorylation Networks](https://curis.ku.dk/ws/files/374844131/Parameter_Region_for_Multistationarity.pdf), *SIAM Journal on Applied Dynamical Systems* 22(3) (2023), §1, network (2) and conjecture, pp. 2025–2026; §2.1, (4) and the discussion following (9), pp. 2028–2029.
- D. Flockerzi, K. Holstein and C. Conradi, [N-site phosphorylation systems with 2N-1 steady states](https://arxiv.org/abs/1312.4774v3), arXiv:1312.4774v3 (2014), abstract and §1, pp. 1–2.
