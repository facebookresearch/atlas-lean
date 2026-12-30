# Jump moments for neutral copying between islands

Let $d\ge 2$ demes have $K\ge 1$ individuals each, of two types. In time $s$, independent Poisson clocks
indexed by ordered pairs $(i,j)$ ring at rates $\mu_{ij}$. At a ring, a uniform sample from deme $j$
is copied into a uniformly chosen position in deme $i$, the two choices being independent even for $i=j$.
Write $x_i$ for the fraction of type $A$ in deme $i$. For Wright's symmetric islands take $b,c>0$ and

$$
q_{ij}=\frac{b}{d-1},\quad \mu_{ij}=\frac{q_{ij}}{K}\quad(i\ne j),
\qquad \mu_{ii}=\frac c2.
$$

The rates for $x_i$ to jump up or down by $1/K$ are, respectively,

$$
(1-x_i)\sum_j\mu_{ij}x_j,\qquad x_i\sum_j\mu_{ij}(1-x_j).
$$

A jump moment at $x$ is the limit as $h\downarrow0$ of the conditional expectation of a product of
increments over $[s,s+h]$, given the current frequencies $x$, divided by $h$. For one increment in
coordinate $i$ and for two increments in coordinates $i,j$ these moments are

$$
\begin{aligned}
a_i^{(1)}(x)&=\frac1K\sum_{j\ne i}\mu_{ij}(x_j-x_i),\\
a_{ii}^{(2)}(x)&=\frac1{K^2}\sum_j\mu_{ij}\big[x_i(1-x_j)+x_j(1-x_i)\big],\\
a_{ij}^{(2)}(x)&=0\qquad(i\ne j).
\end{aligned}
$$

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Sources

- R. A. Blythe, *Ordering in voter models on networks: Exact reduction to a single-coordinate diffusion*,
  J. Phys. A: Math. Theor. 43 (2010), 385003, [arXiv:1006.1557v2](https://arxiv.org/abs/1006.1557v2),
  §2, p. 4; §3, pp. 6–7, (7)–(12), including the mixed moment immediately after (11); and §7.1,
  p. 17, opening paragraph. Here $d,K,b$ denote the paper's $N,M,m$.
