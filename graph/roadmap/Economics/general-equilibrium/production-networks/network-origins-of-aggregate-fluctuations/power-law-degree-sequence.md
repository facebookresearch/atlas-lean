# Power-law degree sequence

For sequences $a_n, b_n > 0$, write:

- $a_n = O(b_n)$ if $\limsup_n a_n/b_n < \infty$;
- $a_n = \Omega(b_n)$ if $\liminf_n a_n/b_n > 0$;
- $a_n = \Theta(b_n)$ if both hold.

A sequence of [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy-and-influence-vector.md) $\mathcal E_n$ with degrees $d^n_i$ has a *power-law degree sequence* with shape parameter $\beta > 1$ if there are:

- a slowly varying function $L$ with $L(t)\, t^{\delta} \to \infty$ and $L(t)\, t^{-\delta} \to 0$ as $t \to \infty$, for every $\delta > 0$;
- positive numbers $c_n = \Theta(1)$;

such that the maximum degree satisfies $d^n_{\max} = \Theta(n^{1/\beta})$, and, for all $n$ and all $k < d^n_{\max}$,

$$P_n(k) = c_n\, k^{-\beta} L(k), \qquad P_n(k) = \frac1n \bigl|\{i : d^n_i > k\}\bigr|.$$

Here $P_n$ is the empirical counter-cumulative distribution of the degrees.

The *second-order degree* of sector $i$ is $q^n_i = \sum_{j} d^n_j\, w^n_{ji}$, the input-share-weighted sum of the degrees of the sectors that use good $i$. The second-order degree sequence has power-law tails with shape parameter $\zeta$ when the same conditions hold with $q^n_i$ in place of $d^n_i$.

## Depends on

- [Cobb–Douglas input–output economy and its influence vector](cobb-douglas-input-output-economy-and-influence-vector.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Notation (p. 1983), Section 3.3, Definition 2, p. 1991, and Section 3.4, equation (11) and Corollary 2, pp. 1994–1995.
