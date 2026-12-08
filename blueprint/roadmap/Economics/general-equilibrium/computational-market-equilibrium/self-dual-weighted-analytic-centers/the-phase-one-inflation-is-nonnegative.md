# The phase-one inflation is nonnegative

Consider $n$ players, each owning one unit of a distinct good, with utility rates $u_{ij} \ge 0$ such that every player $i$ has $u_{ij} > 0$ for some $j$ and every good $j$ has $u_{ij} > 0$ for some $i$. Ye's phase-one problem for the Arrow–Debreu market with these linear utilities asks for $\theta \in \mathbb{R}$, an allocation $x = (x_{ij})$ and prices $p = (p_j)$ with

$$\sum_i x_{ij} = 1 + \theta \ (\text{all } j), \qquad \sum_k u_{ik}x_{ik} \ge \frac{u_{ij}\,p_i}{p_j} \ (\text{all } i, j \text{ with } u_{ij} \ne 0),$$

$x_{ij} \ge 0$ and $p_i > 0$ for all $i, j$, and minimizes $\theta$.

**Theorem.** Every feasible point of the phase-one problem has $\theta \ge 0$.

**Proof.** Fix a feasible $(\theta, x, p)$ and a player $i$, and put $v_i = \sum_k u_{ik}x_{ik}$. Choosing $j$ with $u_{ij} > 0$, the constraint gives $v_i \ge u_{ij}p_i/p_j > 0$. For every $j$,

$$x_{ij}\,p_j\,v_i \ge p_i\,u_{ij}\,x_{ij}:$$

when $u_{ij} \ne 0$ it is the constraint multiplied by $x_{ij}p_j \ge 0$, and when $u_{ij} = 0$ the right side is $0$ and the left side is nonnegative. Summing over $j$ gives $v_i\sum_j x_{ij}p_j \ge p_i v_i$, so $\sum_j x_{ij}p_j \ge p_i$. Summing over $i$,

$$(1 + \theta)\sum_j p_j = \sum_j p_j\sum_i x_{ij} \ge \sum_i p_i,$$

and $\sum_j p_j > 0$ gives $\theta \ge 0$. ∎

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 3.2, the system (19), the phase-one problem (20) and Lemma 1 with its proof. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Pages 19–20.
