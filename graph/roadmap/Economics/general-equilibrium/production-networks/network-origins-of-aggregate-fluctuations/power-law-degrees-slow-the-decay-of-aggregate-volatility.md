# Power-law degrees slow the decay of aggregate volatility

Consider a sequence of [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy.md) $\mathcal E_n$ whose log sectoral shocks are independent across sectors, with mean zero and variances in a fixed interval $(\underline\sigma^2, \bar\sigma^2)$ with $\underline\sigma > 0$. Let $y_n = v_n^{\top}\varepsilon_n$ be aggregate output, with $v_n$ the influence vector.

**Theorem.**

1. If the economies have a [power-law degree sequence](power-law-degree-sequence.md) with shape parameter $\beta \in (1, 2)$, then for every $\delta > 0$,

    $$(\operatorname{var} y_n)^{1/2} = \Omega\bigl(n^{-(\beta - 1)/\beta - \delta}\bigr).$$

2. If their second-order degree sequences have power-law tails with shape parameter $\zeta \in (1, 2)$, then for every $\delta > 0$,

    $$(\operatorname{var} y_n)^{1/2} = \Omega\bigl(n^{-(\zeta - 1)/\zeta - \delta}\bigr).$$

## Depends on

- [Aggregate output is an influence-weighted sum of sectoral shocks](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md)
- [Power-law degree sequence](power-law-degree-sequence.md)
- [Cobb–Douglas input–output economy](cobb-douglas-input-output-economy.md)
- [Degree of a sector](degree.md)
- [Influence vector](influence-vector.md)

## Proof depends on

- [Degree asymmetry bounds aggregate volatility from below](degree-asymmetry-bounds-aggregate-volatility-from-below.md)
- [Second-order interconnections bound aggregate volatility from below](second-order-interconnections-bound-aggregate-volatility-from-below.md)

## Proof sketch

A proof must bound $\frac1n \bigl(\sum_i (d^n_i)^2\bigr)^{1/2}$ from below using the power-law form of the empirical counter-cumulative distribution:

- write $\sum_i (d^n_i)^2$ through $P_n$;
- use $d^n_{\max} = \Theta(n^{1/\beta})$ and the growth bounds on $L$;
- apply part 1 of [degree asymmetry bounds aggregate volatility from below](degree-asymmetry-bounds-aggregate-volatility-from-below.md).

Part 2 needs the analogous bound for second-order degrees, and the corresponding lower bound of [second-order interconnections bound aggregate volatility from below](second-order-interconnections-bound-aggregate-volatility-from-below.md) in terms of $\sum_i (q^n_i)^2$. The source derives that bound in the proof of its Theorem 3.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Corollary 1, p. 1991, and Corollary 2, p. 1995, with their proofs in Appendix B.
