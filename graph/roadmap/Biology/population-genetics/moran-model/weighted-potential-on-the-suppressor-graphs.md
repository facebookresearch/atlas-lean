# The weighted potential does not increase in expectation on the suppressor graphs

For $r > 1$ and integers $a, k \ge 1$ with $a^2k > 1$, give each vertex $v \in V_i$ of the
[graph $H_{a,k}$](goldberg-lapinskas-richerby-suppressor-graphs.md) the weight $\sigma(v) = \sigma_i$, where

$$\sigma_0 = \frac{r(ak + 1)}{k(a^2k - 1)}, \qquad \sigma_1 = 1, \qquad \sigma_2 = 2r + \frac{kar^2}{a^2k - 1},
\qquad \sigma_3 = k,$$

and let $\sigma(S) = \sum_{v \in S} \sigma(v)$ for a set $S$ of vertices.

Let $r > 1$, $a = \lceil 7r^2/2 \rceil$ and let $k \ge 28$ be an integer. Consider the birth–death Moran process on
$H_{a,k}$ with mutant fitness $r$ and resident fitness $1$, whose [transition matrix](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md) $P$ is that of the
node-dependent process with fitness $r$ at every mutant and $1$ at every resident. Then for every set $S$ of vertices with
$0 < \sigma(S) < k$,

$$\sum_T P(S, T)\,\bigl(\sigma(T) - \sigma(S)\bigr) \le 0,$$

the sum running over all sets $T$ of vertices: from $S$, one step of the process does not increase $\sigma$ in
expectation.

## Depends on

- [The suppressor graphs $H_{a,k}$ of Goldberg, Lapinskas and Richerby](goldberg-lapinskas-richerby-suppressor-graphs.md)
- [Transition matrix of the birth-death Moran process with node-dependent fitness](../../population-dynamics/evolutionary-games-graphs-and-within-host-models/moran-processes-and-fixation-on-graphs/evolutionary-dynamics-on-graphs/transition-matrix-2.md)

## Proof sketch

Writing $W(S) = r\,|S| + |V(H_{a,k}) \setminus S|$ for the total fitness of all vertices when $S$ is the set of mutants, $d$ for the degree and $N(x)$ for the neighbours of $x$, the expected change
is

$$\frac{1}{W(S)} \sum_{x \in S} f_S(x), \qquad f_S(x) = \sum_{y \in N(x) \setminus S}
\Bigl(\frac{r\sigma(y)}{d(x)} - \frac{\sigma(x)}{d(y)}\Bigr).$$

Since $\sigma(S) < k$, at most $k - 1$ vertices of $V_1$ lie in $S$ and none of $V_3$ does. Then $f_S(x) \le 0$ for
$x \in S \cap V_0$. If $S'$ is the set of vertices of $S \cap V_1$ whose neighbour in $V_2$ also lies in $S$, the sum of
$f_S$ over $S' \cup (S \cap V_2)$ is at most $0$. Finally $f_S(x) \le 0$ for $x \in (S \cap V_1) \setminus S'$,
because $f(x) = r^3 + 3xr^2 - x^2$ is decreasing on $[3r^2/2, \infty)$, so $f(a) \le -3r^4/4$, together with $k \ge 28$ and
$a \le 9r^2/2$ (as $r > 1$).

## Sources

- L. A. Goldberg, J. Lapinskas and D. Richerby, "Phase transitions of the Moran process and algorithmic consequences", *Random Structures & Algorithms* 56 (2020), 597–647, doi:10.1002/rsa.20890 (checked with Crossref); read as arXiv:1804.02293v4, <https://arxiv.org/abs/1804.02293v4>: Section 8, the weights before Lemma 62, Lemma 62 and its proof.
