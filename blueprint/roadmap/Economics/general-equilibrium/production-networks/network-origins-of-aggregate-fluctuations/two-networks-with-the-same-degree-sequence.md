# Two networks with the same degree sequence

Fix integers $d \ge 2$ and $\tilde d \ge 1$, let $n = d + (d - 1)\tilde d$, and fix a labor share $\alpha \in (0, 1)$. Consider two [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy-and-influence-vector.md) with $n$ sectors, in which every sector has exactly one supplier, with input share $1$. Write $j \to i$ when $j$ supplies $i$, so that $w_{ij} = 1$.

- **Network $W$ (common supplier).** Sector $1$ supplies itself and sectors $2, \dots, d$. Each sector $i \in \{2, \dots, d\}$ supplies $\tilde d$ further sectors, which supply nobody.
- **Network $\hat W$ (no common supplier).** Each sector $i \in \{1, \dots, d\}$ supplies itself. In addition, sector $1$ supplies $d - 1$ further sectors, and each sector $i \in \{2, \dots, d\}$ supplies $\tilde d - 1$ further sectors. These further sectors supply nobody.

**Theorem.**

1. Both networks have the same degrees: sector $1$ has degree $d$, sectors $2, \dots, d$ have degree $\tilde d$, and all other sectors have degree $0$.
2. Their [second-order interconnectivity coefficients](second-order-interconnectivity-coefficient.md) satisfy $\tau_2(\hat W) = 0$ and, along sequences with $d \to \infty$, $\tau_2(W) = \Theta(n^2)$.

3. The influence vectors are, for $W$,

    $$v_1 = \frac1n + \frac{(1-\alpha)(d-1)}{\alpha}\, v_2, \qquad v_i = \frac{\alpha}{n} + \frac{\alpha(1-\alpha)\tilde d}{n} \ (2 \le i \le d), \qquad v_i = \frac{\alpha}{n} \ \text{otherwise},$$

    and for $\hat W$,

    $$\hat v_1 = \frac{1 + (1-\alpha)(d-1)}{n}, \qquad \hat v_i = \frac{1 + (1-\alpha)(\tilde d - 1)}{n} \ (2 \le i \le d), \qquad \hat v_i = \frac{\alpha}{n} \ \text{otherwise}.$$

4. The asymptotic orders of $\|v\|_2$ and $\|\hat v\|_2$ follow from the explicit influence vectors of part 3.

## Depends on

- [Cobb–Douglas input–output economy and its influence vector](cobb-douglas-input-output-economy-and-influence-vector.md)
- [Second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md)

## Proof depends on

- [Invertibility of 1 − A when row sums are below one](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.4, Example 2, Figure 4 and footnote 17, pp. 1992–1993, and Example 2 continued, p. 1994.
