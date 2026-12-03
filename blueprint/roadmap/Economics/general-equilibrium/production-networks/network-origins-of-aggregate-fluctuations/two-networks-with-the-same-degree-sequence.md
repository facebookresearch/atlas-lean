# Two networks with the same degree sequence

Fix integers $d \ge 2$ and $\tilde d \ge 1$, let $n = d + (d - 1)\tilde d$, and fix a labor share $\alpha \in (0, 1)$. Consider two [Cobb–Douglas input–output economies](cobb-douglas-input-output-economy-and-influence-vector.md) with $n$ sectors, in which every sector has exactly one supplier, with input share $1$. Write $j \to i$ when $j$ supplies $i$, so that $w_{ij} = 1$.

- **Network $W$ (common supplier).** Sector $1$ supplies itself and sectors $2, \dots, d$. Each sector $i \in \{2, \dots, d\}$ supplies $\tilde d$ further sectors, which supply nobody.
- **Network $\hat W$ (no common supplier).** Each sector $i \in \{1, \dots, d\}$ supplies itself. In addition, sector $1$ supplies $d - 1$ further sectors, and each sector $i \in \{2, \dots, d\}$ supplies $\tilde d - 1$ further sectors. These further sectors supply nobody.

**Theorem.**

1. Both networks have the same degrees: sector $1$ has degree $d$, sectors $2, \dots, d$ have degree $\tilde d$, and all other sectors have degree $0$.
2. Their [second-order interconnectivity coefficients](second-order-interconnectivity-coefficient.md) are

    $$\tau_2(W) = (d - 1)(d - 2)\, \tilde d^{\,2}, \qquad \tau_2(\hat W) = 0.$$

3. The influence vectors are, for $W$,

    $$v_1 = \frac1n + \frac{(1-\alpha)(d-1)}{\alpha}\, v_2, \qquad v_i = \frac{\alpha}{n} + \frac{\alpha(1-\alpha)\tilde d}{n} \ (2 \le i \le d), \qquad v_i = \frac{\alpha}{n} \ \text{otherwise},$$

    and for $\hat W$,

    $$\hat v_1 = \frac{1 + (1-\alpha)(d-1)}{n}, \qquad \hat v_i = \frac{1 + (1-\alpha)(\tilde d - 1)}{n} \ (2 \le i \le d), \qquad \hat v_i = \frac{\alpha}{n} \ \text{otherwise}.$$

4. The influence vectors satisfy

    $$\frac{(1-\alpha)^2}{4} \le \|v\|_2 \le 1, \qquad \frac{1-\alpha}{\sqrt 2}\Bigl(\frac{d}{n} + \frac{1}{4\sqrt d}\Bigr) \le \|\hat v\|_2 \le \frac{d}{n} + \frac{\sqrt 3}{\sqrt d}.$$

So along sequences with $d \to \infty$, the two economies have the same degree sequences. In the first, the norm of the influence vector stays bounded away from zero, while in the second it is $\Theta(d/n + d^{-1/2})$, which tends to $0$ when $d \to \infty$ and $d/n \to 0$. For instance, with $d = \Theta(\sqrt n)$ it is $\Theta(n^{-1/4})$.

**Proof.**

1. The degree $d_i = \sum_j w_{ji}$ is the number of sectors that $i$ supplies. This count is $1 + (d - 1)$ for sector $1$ in both networks, $\tilde d$ for sectors $2, \dots, d$ (in $\hat W$, $1 + (\tilde d - 1)$), and $0$ for the others.
2. In

    $$\tau_2(W) = \sum_i \sum_{j \ne i} \sum_{k \ne i, j} w_{ji} w_{ki} d_j d_k,$$

    only suppliers $i$ with at least two customers other than themselves and of positive degree contribute.

    - In $W$, that is only $i = 1$, with customers $2, \dots, d$ of degree $\tilde d$, which gives $(d-1)(d-2)\tilde d^{\,2}$.
    - In $\hat W$, every customer of $i$ other than $i$ has degree $0$, so $\tau_2(\hat W) = 0$.
3. The influence vector solves $v = \frac{\alpha}{n}\mathbf 1 + (1-\alpha) W^{\top} v$, that is, $v_i = \frac{\alpha}{n} + (1-\alpha) \sum_{j:\, i \to j} v_j$. It is unique because $I - (1-\alpha)W^{\top}$ is [invertible](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md).
    - Sectors with no customers have $v_i = \alpha/n$.
    - In $W$: sectors $2, \dots, d$ have $\tilde d$ such customers, and sector $1$ satisfies $v_1 = \frac{\alpha}{n} + (1-\alpha)\bigl(v_1 + (d-1) v_2\bigr)$.
    - In $\hat W$: sector $i \le d$ satisfies

        $$\hat v_i = \frac{\alpha}{n} + (1-\alpha)\bigl(\hat v_i + c_i \frac{\alpha}{n}\bigr),$$

        with $c_1 = d - 1$ and $c_i = \tilde d - 1$ otherwise.

    Solving these linear equations gives the stated values.

4. Both vectors have nonnegative entries summing to $1$: they are the [equilibrium sales shares](aggregate-output-is-influence-weighted-sum-of-sectoral-shocks.md), and directly, summing the defining equation over $i$ gives $\sum_i v_i = \alpha + (1-\alpha)\sum_i v_i$. Hence $\|v\|_2, \|\hat v\|_2 \le 1$. Since $\tilde d \ge 1$, $n \ge 2d - 1$, so $n - d \ge (n-1)/2 \ge n/4$.
    - *Lower bound for $v$.*

        $$\|v\|_2 \ge v_1 \ge \frac{(1-\alpha)(d-1)}{\alpha} \cdot \frac{\alpha(1-\alpha)\tilde d}{n} = (1-\alpha)^2\frac{n - d}{n} \ge \frac{(1-\alpha)^2}{4}.$$

    - *Bounds for $\hat v$.*

        $$n^2 \|\hat v\|_2^2 = (\alpha + (1-\alpha)d)^2 + (d-1)(\alpha + (1-\alpha)\tilde d)^2 + \alpha^2 (n - d).$$

        Each bracket lies between $(1-\alpha)$ times and $1$ times $d$, respectively $\tilde d$.

        - Upper: using

            $$(d-1)\tilde d^{\,2} = (n-d)\tilde d \le n \cdot \frac{n}{d-1} \le \frac{2n^2}{d}$$

            and $n - d \le n \le n^2/d$, we get $\|\hat v\|_2^2 \le \frac{d^2}{n^2} + \frac{3}{d}$, hence $\|\hat v\|_2 \le \frac dn + \frac{\sqrt 3}{\sqrt d}$.

        - Lower: $(d-1)\tilde d^{\,2} = \frac{(n-d)^2}{d-1} \ge \frac{n^2}{16 d}$, so

            $$\|\hat v\|_2^2 \ge (1-\alpha)^2\bigl(\frac{d^2}{n^2} + \frac{1}{16d}\bigr).$$

            With $\sqrt{x^2 + y^2} \ge (x + y)/\sqrt 2$, this gives the lower bound. ∎

The source specifies the two networks in its Figure 4. This page reads each figure edge, directed from supplier to customer, as an input share of $1$.

## Depends on

- [Cobb–Douglas input–output economy and its influence vector](cobb-douglas-input-output-economy-and-influence-vector.md)
- [Second-order interconnectivity coefficient](second-order-interconnectivity-coefficient.md)

## Proof depends on

- [Invertibility of 1 − A when row sums are below one](../../leontief-input-output-model/is-unit-one-sub-of-row-sum-lt-one.md)

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.4, Example 2, Figure 4 and footnote 17, pp. 1992–1993, and Example 2 continued, p. 1994.
