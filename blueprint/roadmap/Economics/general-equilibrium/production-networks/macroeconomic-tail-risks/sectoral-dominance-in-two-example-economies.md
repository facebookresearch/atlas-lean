# Sectoral dominance in two example economies

Domar weights are $v^{\top} = \beta^{\top}(I - \mu A)^{-1}$, as in [aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md), with $\mu \in [0, 1)$.

**Theorem.**

1. *(A star supplier.)* Let $\beta_i = 1/n$ and $1 \le k \le n$. Suppose sectors $1, \dots, k$ use only good $1$ ($a_{i1} = 1$ for $i \le k$) and every other sector uses only its own good ($a_{ii} = 1$ for $i > k$). Then

    $$v_1 = \frac{\mu k}{n(1-\mu)} + \frac1n, \qquad v_i = \frac1n\ (2 \le i \le k), \qquad v_i = \frac{1}{n(1-\mu)}\ (i > k).$$

    Hence $v_{\max} = v_1$ when $k \ge 2$, and

    $$\|v\| = \frac{1}{n(1-\mu)}\sqrt{(\mu k + 1 - \mu)^2 + (k-1)(1-\mu)^2 + n - k}.$$

    For fixed $\mu \in (0, 1)$, $\delta_n \to \infty$ if and only if $k = k_n \to \infty$.

2. *(A preferred good.)* Let $\mu = 0$, $\beta_1 = s/n$ and $\beta_i = (1 - s/n)/(n-1)$ for $i \ne 1$, with $1 \le s < n$. Then $v = \beta$, $v_{\max} = s/n$, $\|v\| = \frac1n\sqrt{s^2 + (n-s)^2/(n-1)}$, and $\delta_n \to \infty$ if and only if $s = s_n \to \infty$.

**Proof.** *Part 1.* Write $x = v^{\top}$, so that $x(I - \mu A) = \beta^{\top}$, that is, $x_i = \frac1n + \mu\sum_jx_ja_{ji}$.

- For $i > k$, only $a_{ii} = 1$ feeds good $i$, so $x_i = \frac1n + \mu x_i$ and $x_i = \frac{1}{n(1-\mu)}$.
- For $2 \le i \le k$, no sector uses good $i$, so $x_i = \frac1n$.
- Good $1$ is used by sectors $1, \dots, k$, so

    $$x_1 = \frac1n + \mu(x_1 + \sum_{i=2}^kx_i) = \frac1n + \mu x_1 + \mu\frac{k-1}{n}.$$

    Thus

    $$x_1 = \frac{1 + \mu(k-1)}{n(1-\mu)} = \frac{\mu k}{n(1-\mu)} + \frac1n.$$

Summing squares gives $\|v\|$. Then

$$\delta_n = \frac{v_1\sqrt n}{\|v\|} = \frac{\sqrt n\,(\mu k + 1 - \mu)}{\sqrt{(\mu k + 1 - \mu)^2 + (k-1)(1-\mu)^2 + n - k}}.$$

- If $k$ stays bounded along a subsequence, the numerator of $\delta_n^2$ is $O(n)$ and the denominator is at least $n - k$, so $\delta_n$ stays bounded there.
- If $k \to \infty$, then since $k \le n$ the denominator is at most $C(k^2 + n)$ for a constant $C$, so

    $$\delta_n^2 \ge \frac{\mu^2k^2n}{C(k^2 + n)} \ge \frac{\mu^2}{2C}\min(k^2, n) \to \infty.$$

*Part 2.* With $\mu = 0$, $v = \beta$. The weight $\beta_1 = s/n$ is the largest, because $s/n \ge (1 - s/n)/(n-1)$ is equivalent to $s \ge 1$. Also $\|v\|^2 = s^2/n^2 + (n-1)\bigl(\frac{n-s}{n(n-1)}\bigr)^2$, so $\delta_n^2 = \frac{s^2n}{s^2 + (n-s)^2/(n-1)}$. If $s$ stays bounded along a subsequence, the denominator is at least $(n-s)^2/(n-1)$, which grows like $n$, so $\delta_n$ stays bounded. If $s \to \infty$, the denominator is at most $s^2 + n$, so

$$\delta_n^2 \ge \frac{s^2n}{s^2 + n} \ge \frac12\min(s^2, n) \to \infty.$$

∎

## Depends on

- [Sectoral dominance and exponential tails](sectoral-dominance-and-exponential-tails.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section III.B, Examples 2 and 3 and Figure 2. Pages 68–69.
