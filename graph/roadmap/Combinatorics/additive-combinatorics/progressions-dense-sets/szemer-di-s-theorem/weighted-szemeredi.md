# Weighted Szemerédi theorem

For every natural number $k \ge 1$ and every real number
$\delta > 0$ there are a constant $c > 0$ and a natural number $N_0$ such that for every
$N \ge N_0$ and every $f : \mathbb{Z}/N\mathbb{Z} \to [0, 1]$ with $\mathbb{E}_x f(x) \ge \delta$,

$$\mathbb{E}_{x, d \in \mathbb{Z}/N\mathbb{Z}} \prod_{j < k} f(x + j d) \ge c.$$

Proof: apply `varnavides_nat` to the set where $f \ge \delta / 2$; each progression it counts
contributes at least $(\delta / 2)^k$ to the average.

## Sources

- D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, Theorem 4.1 in the numbering of arXiv:1403.2957v2.
