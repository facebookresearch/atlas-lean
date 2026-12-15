# Uniform clock-tree prior with dated tips

Let a clock tree have $n \ge 3$ labelled tips with ages $0 \le a_1 \le a_2 \le \dots \le a_n$ (age measured backward from the present; extant tips have age $0$, fossil tips positive ages), $n - 2$ non-root interior nodes, and a root of age $r$. The uniform clock-tree prior generates a tree as follows:

1. draw each tip age independently from its own prior $f_i$ (a point mass at $0$ for extant tips) and sort;
2. draw the root age $r$ from a density $h$ conditioned on $r > a_n$;
3. draw $x_i \sim \mathrm{Uniform}(a_{i+1}, r)$ independently for $i = 1, \dots, n-2$ and sort them into interior node ages $t_{(1)} < \dots < t_{(n-2)}$;
4. visiting interior nodes from youngest to oldest, merge a uniformly random pair of the lineages present at that age; the last two lineages merge at the root.

Divide $(a_2, r)$ into the $n - 2$ coalescence intervals $I_j = (a_{j+1}, a_{j+2})$ for $1 \le j \le n - 3$ and $I_{n-2} = (a_{n-1}, r)$. For a tree $\tau$, let $m_j$ be the number of interior nodes in $I_j$ and $k_j$ the number of lineages entering $I_j$, that is, present just above $a_{j+1}$. Then the density of $\tau$ is

$$p(\tau) \;=\; h(r \mid r > a_n) \prod_{i=1}^{n} f_i(a_i) \prod_{j=1}^{n-2} \frac{1}{r - a_{j+1}} \, \frac{2^{m_j}\,(k_j - m_j)!}{k_j!}, \qquad h(r \mid r > a_n) = \frac{h(r)}{\int_{a_n}^{\infty} h(u)\,du}.$$

The page assumes $a_{n-1} < a_n$ and that every interior node is younger than $a_n$ for this formula.

## Expansion

This prior avoids the birth–death model's assumptions about fossilization and extant sampling fractions. In the hymenopteran case study, total-evidence dating with 45 fossil tips placed the crown group of Hymenoptera in the Carboniferous, about 309 million years ago (95% interval 291–347 million years ago).

## Sources

- F. Ronquist, S. Klopfstein, L. Vilhelmsen, S. Schulmeister, D. L. Murray, A. P. Rasnitsyn, "A total-evidence approach to dating with fossils, applied to the early radiation of the Hymenoptera", *Systematic Biology* 61(6) (2012) 973–999, Abstract; Materials and Methods, "Tree Model", pp. 979–980 (the construction, and the density $p(\tau)$ in closed form as a product of per-interval factors over the coalescence intervals), <https://doi.org/10.1093/sysbio/sys058> (PMC3478566).
