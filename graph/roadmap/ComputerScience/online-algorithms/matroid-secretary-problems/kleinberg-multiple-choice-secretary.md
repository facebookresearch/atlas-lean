# Kleinberg: the multiple-choice secretary problem

Kleinberg showed that when up to $k$ items may be selected from a randomly ordered set of nonnegative numbers, a recursive sampling algorithm obtains expected total value at least $(1 - 5/\sqrt{k})$ times the sum of the $k$ largest numbers.

**Theorem (Kleinberg, 2005).** Let $S$ be a finite set of $n \ge 0$ distinct nonnegative real numbers (distinctness rules out ties), presented to an online algorithm one at a time in uniformly random order; the algorithm knows $n$, observes each number on arrival, and decides irrevocably whether to select it, selecting at most $k$ numbers in total, where $k = 2^j$ for an integer $j \ge 0$. Let $v$ be the sum of the $\min\{k, n\}$ largest elements of $S$ ($v = 0$ if $n = 0$). The algorithm $A(k, n)$ is defined recursively. If $k \ge n$ (in particular if $n = 0$), it selects every element, which attains $v$. Otherwise, if $k = 1$, it runs the classical secretary rule: observe the first $\lfloor n/e \rfloor$ elements without selecting, then select the first later element exceeding all elements seen before it, if any. Otherwise ($2 \le k \lt n$), it draws $m$ from the binomial distribution $\mathrm{Bin}(n, 1/2)$ independently of the order, runs $A(k/2, m)$ on the first $m$ elements, and after the $m$-th element selects every element that exceeds $y_{k/2}$, the $(k/2)$-th largest of the first $m$ elements, until $k$ elements have been selected in total or the input ends; if $m \lt k/2$, the threshold does not exist and is taken to be $-\infty$. Then the expected sum of the selected elements is at least

$$
\Bigl(1 - \frac{5}{\sqrt{k}}\Bigr) v .
$$

Kleinberg states the same bound for every $k \ge 1$, with budget $\lfloor k/2 \rfloor$ in the recursive call; the restriction to powers of two keeps every budget in the recursion exact, which is the case the source's proof sketch writes out. The added base case $k \ge n$ only replaces the algorithm by an optimal one on inputs where all elements fit.

The bound is informative only for $k \ge 26$, since $1 - 5/\sqrt{k} \le 0$ for $k \le 25$.

## Remarks

Kleinberg (Section 1) also reports a matching lower bound: the competitive ratio of every algorithm is $1 - \Omega(\sqrt{1/k})$. The paper leaves this bound out for lack of space and gives no proof of it, so it is not part of the statement above.

## Expansion

The proof is by induction on $k$, following the recursion; the cases $k \ge n$ are immediate, so assume $k \lt n$. Let $T$ be the set of the $k$ largest elements, which exists because $k \lt n$, and give each element modified value equal to its value if it lies in $T$ and $0$ otherwise, preserving the original order to break ties among modified zeros. Because $m \sim \mathrm{Bin}(n, 1/2)$, the set $Y$ of the first $m$ elements is a uniformly random subset of $S$, so $|Y \cap T| \sim \mathrm{Bin}(k, 1/2)$ and, conditional on $|Y \cap T| = r$, the expected modified value of $Y$ is $(r/k)v$. The induction hypothesis for the budget $\ell = k/2$, applied conditionally on $Y$ (whose arrival order is uniform given $Y$), bounds the expected modified value selected within $Y$ by $(1 - 5/\sqrt{k/2})$ times the expected modified value of the top $\ell$ elements of $Y$, which is at least $\sum_r \Pr(|Y \cap T| = r)\min\{r, \ell\} v/k \ge (1 - \frac{1}{2\sqrt{k}})\frac{v}{2}$; this lower bound is valid even when $1 - 5/\sqrt{k/2}$ is negative, since selected values are nonnegative. For the remaining elements $Z$, read the elements in decreasing value order, coupling their independent half-sample assignments with an infinite fair coin sequence. The number $q$ assigned to $Z$ before the $\ell$-th assignment to $Y$ is the smaller of the infinite-sequence count and $|Z|$. Since $k<n$, if truncation occurs then $|Y|<\ell$ and $|Z|>\ell$, so truncation only decreases the absolute deviation from $\ell$. The infinite count has mean $\ell$ and variance $2\ell=k$, hence $\mathbb{E}|q - \ell| \le \sqrt{k}$, and, conditional on $r = |q - \ell|$, the expected modified value selected from $Z$ is at least $(1/2 - r/k)v$, hence at least $(1/2 - 1/\sqrt{k})v$ unconditionally. Adding the two estimates, $(1 - 5\sqrt{2}/\sqrt{k})(1 - \frac{1}{2\sqrt k})\frac{1}{2} + \frac12 - \frac{1}{\sqrt k} \ge 1 - \frac{5}{\sqrt k}$ for every $k \ge 1$, which completes the induction.

Key unstated prerequisites needed before this node is ready for formalization:

- The classical secretary rule and the random-order model, and the fact that a $\mathrm{Bin}(n, 1/2)$-length prefix of a uniformly random order is a uniformly random subset.
- Binomial concentration for $|Y \cap T|$, and stochastic domination of the counts $q_i$ by geometric random variables.
- The induction on $k$ through the recursive structure, including verification of the estimates on the event $m \lt \ell$ under the stated threshold convention.

## Depends on

- [Non-asymptotic 1/e bounds for the secretary problem](../prophet-and-secretary-stopping-rules/secretary-nonasymptotic-bounds.md)

## Proof depends on

- [Non-asymptotic 1/e bounds for the secretary problem](../prophet-and-secretary-stopping-rules/secretary-nonasymptotic-bounds.md)

## Sources

- R. Kleinberg, “A multiple-choice secretary algorithm with applications to online auctions”, *Proceedings of the 16th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2005)*, ACM and SIAM (2005), 630–631, author's copy at [http://www.cs.cornell.edu/~rdk/papers/MultSec.pdf](http://www.cs.cornell.edu/~rdk/papers/MultSec.pdf) (Section 2: the recursive algorithm and Theorem 2.1, the bound $(1 - 5/\sqrt{k})v$; the proof sketch takes the recursive budget to be $k/2$).
