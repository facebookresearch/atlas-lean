# Charikar–Chen–Farach-Colton: CountSketch

Charikar, Chen and Farach-Colton introduced CountSketch, a linear sketch of signed hash buckets that estimates every coordinate of a turnstile frequency vector within an error governed by the $\ell_2$ norm of its tail, and used it to find approximate top-$k$ items in small space.

**Theorem (Charikar, Chen and Farach-Colton, 2004).** Let $f \in \mathbb{Z}^n$, $n \ge 1$, be the frequency vector of a stream of updates $(i, \pm 1)$. For $t$ rows and $b$ buckets per row, choose hash functions $h_r : [n] \to [b]$ and sign functions $s_r : [n] \to \{\pm 1\}$, $r = 1, \dots, t$, each family pairwise independent with uniformly distributed values, with all $2t$ functions independent of each other, and maintain the counters $C_r[c] = \sum_{i : h_r(i) = c} s_r(i) f_i$. Let $\hat f_i = \mathrm{median}_r\, s_r(i)\, C_r[h_r(i)]$. For $1 \le k \le n$ let $f_{\mathrm{tail}(k)}$ be $f$ with $k$ coordinates of largest absolute value set to zero (its norm does not depend on ties) and $f_{(k)}$ the $k$-th largest absolute value of a coordinate. Let $0 \lt \delta \lt 1$. (a) Point queries: if $b \ge 8k$ and $t \ge c_0 \log(2n/\delta)$ for a suitable absolute constant $c_0$, then with probability at least $1 - \delta$, simultaneously for all $i \in [n]$,

$$
|\hat f_i - f_i| \le \sqrt{8}\, \frac{\|f_{\mathrm{tail}(k)}\|_2}{\sqrt{b}} .
$$

In particular, if $f$ has at most $k$ nonzero coordinates, all estimates are exact with probability at least $1 - \delta$. (b) Approximate top-$k$: let $0 \lt \varepsilon \lt 1$. If $f_{(k)} \ne 0$ and a bound $\Lambda \ge \|f_{\mathrm{tail}(k)}\|_2 / (\varepsilon |f_{(k)}|)$ is supplied in advance, take $b \ge \max\{8k, 32\Lambda^2\}$; if $f_{(k)} = 0$, take $b \ge 8k$; in both cases take $t \ge c_0 \log(2n/\delta)$ as in (a). Then with probability at least $1 - \delta$ the $k$ indices with the largest $|\hat f_i|$ (ties broken arbitrarily) include every $i$ with $|f_i| \gt (1 + \varepsilon)|f_{(k)}|$, and every listed $i$ has $|f_i| \ge (1 - \varepsilon)|f_{(k)}|$. With the smallest admissible integer widths and row counts (taking $\Lambda=0$ when $f_{(k)}=0$), the sketch has $tb = O(\max\{k, \Lambda^2\} \log(2n/\delta))$ counters; each update and each point query takes $O(t)$ time, while listing the top $k$ estimates offline evaluates all $n$ point queries, in $O(nt)$ time (the source maintains candidates with a heap during an insertion-only stream).

## Expansion

Fix $i$ and a row $r$, and drop the index $r$. The row estimate is $s(i) C[h(i)] = f_i + \sum_{j \ne i,\, h(j) = h(i)} s(i)s(j) f_j$. Let $T$ be a set of $k$ largest coordinates and split the error into the part from $T \setminus \{i\}$ and the light part $L = \sum_{j \notin T \cup \{i\},\ h(j) = h(i)} s(i)s(j) f_j$. By pairwise independence of $h$, $\Pr[h(j) = h(i)] = 1/b$ for every $j \ne i$, unconditionally, so the probability that some $j \in T \setminus \{i\}$ collides with $i$ is at most $k/b \le 1/8$. Independently of any conditioning on heavy collisions, the light part has mean zero and, because the signs are pairwise independent and independent of $h$, $\mathbb{E}[L^2] = \sum_{j \notin T \cup \{i\}} \Pr[h(j) = h(i)]\, f_j^2 \le \|f_{\mathrm{tail}(k)}\|_2^2 / b$; when the tail norm vanishes, $L=0$ identically. Otherwise Chebyshev's inequality gives $\Pr[|L| \gt \sqrt{8}\,\|f_{\mathrm{tail}(k)}\|_2/\sqrt{b}] \le 1/8$. By a union bound, the row estimate is within $\sqrt{8}\,\|f_{\mathrm{tail}(k)}\|_2/\sqrt{b}$ of $f_i$ with probability at least $3/4$. The rows are independent, so the median is accurate unless at least half of the rows fail, which by a Chernoff bound has probability at most $\delta/n$ for $t \ge c_0 \log(2n/\delta)$; a union bound over $i$ gives (a).

For (b), the choice of $b$ makes every estimate accurate within $\varepsilon |f_{(k)}|/2$. The $k$ coordinates of absolute value at least $|f_{(k)}|$ have estimates of absolute value at least $(1 - \varepsilon/2)|f_{(k)}|$, so every listed index has an estimate of absolute value at least $(1 - \varepsilon/2)|f_{(k)}|$ and a true coordinate of absolute value at least $(1 - \varepsilon)|f_{(k)}|$; and an index with $|f_i| \gt (1 + \varepsilon)|f_{(k)}|$ has an estimate of absolute value above $(1 + \varepsilon/2)|f_{(k)}|$, which only indices with $|f_j| \gt |f_{(k)}|$, fewer than $k$ of them, can match, so it is listed. If $f_{(k)} = 0$, $f$ has fewer than $k$ nonzero coordinates and all estimates are exact. Without an a priori bound $\Lambda$, the width cannot be chosen from the unknown ratio $\|f_{\mathrm{tail}(k)}\|_2/(\varepsilon f_{(k)})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Turnstile streams and linear sketches.
- Pairwise independent hash and sign families, and the second-moment computation for the signed light part.
- Chebyshev and Chernoff bounds and the median of independent estimates.
- The deterministic argument converting uniform point-query accuracy $\varepsilon |f_{(k)}|/2$ into the approximate top-$k$ guarantee.

## Depends on

- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)
- [Is Pairwise Independent](../../../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/is-pairwise-independent.md)

## Proof depends on

- [Linear sketch](../optimal-distinct-elements-and-lp-sampling/linear-sketch.md)
- [Is Pairwise Independent](../../../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/is-pairwise-independent.md)
- [Signed sketch of a bag's key histogram](../../frequency-moments-of-data-streams/ams-sketch.md)

## Sources

- M. Charikar, K. Chen and M. Farach-Colton, “Finding frequent items in data streams”, *Theoretical Computer Science* 312(1) (2004), 3–15, [doi:10.1016/s0304-3975(03)00400-6](https://doi.org/10.1016/s0304-3975(03)00400-6) (the CountSketch data structure, its point-query error bound in terms of the tail $\ell_2$ norm, and the approximate top-$k$ algorithm).
