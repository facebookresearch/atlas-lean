# The Count-Min sketch

Let $n \in \mathbb{N}$ be the number of keys, $\varepsilon > 0$ and
$0 < \delta < 1$, and put $k = \lceil 2/\varepsilon \rceil$ and
$t = \lceil \log_2(1/\delta) \rceil$, so that $t \ge 1$. A stream is a finite list of updates
$(j, c)$ with a key $j \in \{0, \dots, n - 1\}$ and a weight $c \in \mathbb{N}$, zero allowed;
the frequency $f_j$ is the total weight of the updates to $j$. A hash family is a finite set $S$
of seeds with a function $h_s$ from the keys to $\{0, \dots, k - 1\}$ for each seed $s$; it has
the *collision condition* when $S$ is nonempty and, for all distinct keys $x \ne y$, at most
$|S|/k$ seeds $s$ give $h_s(x) = h_s(y)$. A *2-universal* family has nonempty $S$ and, for
any two distinct keys, a uniform seed gives a uniform ordered pair of outputs among all $k^2$
pairs. This implies the collision condition. With row seeds
$s_0, \dots, s_{t-1} \in S$, the counter $C[i][b] = \sum_{j : h_{s_i}(j) = b} f_j$ is the total
weight of the updates whose key row $i$ hashes to $b$, and the estimate for a key $a$ is
$\hat f_a = \min_i C[i][h_{s_i}(a)]$.

1. For every hash family with the collision condition, every stream and every key $a$,
   $\hat f_a \ge f_a$ for every choice of the row seeds.
2. For the same data, if the $t$ row seeds are drawn uniformly and independently from $S$, the
   event $\hat f_a > f_a + \varepsilon \sum_{j \ne a} f_j$ has probability at most $\delta$.
3. There is a function $B(\varepsilon, \delta, m, n)$, with
   $B = O(\varepsilon^{-1} \log_2(1/\delta) (\log_2 m + \log_2 n))$ as $\varepsilon \to 0^+$,
   $\delta \to 0^+$, $m \to \infty$ and $n \to \infty$ jointly, such that for all $n$,
   $\varepsilon$ and $\delta$ as above some 2-universal family has the following properties for
   every $m \in \mathbb{N}$: every counter of every stream of total weight at most $m$ lies in
   $\{0, \dots, m\}$, and there are at most $2^{B(\varepsilon, \delta, m, n)}$ sketch states, a
   state being $t$ row seeds and a $t \times k$ table of counters in $\{0, \dots, m\}$. So the
   states can be written injectively as strings of $B(\varepsilon, \delta, m, n)$ bits.

Items 1 and 2 hold for every hash family with the collision condition; item 3 gives one
2-universal family for each $n$, $\varepsilon$ and $\delta$, not a bound for all families.

## Sources

- [A. Chakrabarti, *Data Stream Algorithms* (§5.4, Algorithm 9 and the space bound stated after it; §5.4.1; §0.3; Definition 0.4.5)](<https://www.cs.dartmouth.edu/~ac/Teach/data-streams-lecnotes.pdf>): the sketch with $k = 2/\varepsilon$ (Algorithm 9), items 1 and 2 for 2-universal families (Definition 0.4.5) and positive weights (§5.4.1), and the space bound, which the source states with no proof and no named family, with $m$ bounding $\sum_j f_j$ (§0.3). The weaker collision hypothesis in items 1 and 2, zero weights, the ceiling in $k$, and the family, the bit budget and the asymptotic form of item 3 are derived here.
