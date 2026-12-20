# Neutral allele-frequency diffusion on symmetric islands

Fix $d\ge 2$ demes, a total migration rate $b>0$ per lineage and a local coalescence rate $c>0$ per pair.
Put $q_{ij}=b/(d-1)$ for $i\ne j$. In the [copying model](island-copying-jump-moments.md) with $K$
individuals per deme, the diffusion scale is $t=s/K^2$ as $K\to\infty$, with $b,c$ fixed.

Specify the neutral two-allele diffusion $X(t)$ by its infinitesimal moments. The state
$x\in[0,1]^d$ records the frequency of one allele in each deme. The drift vector $B$ and infinitesimal
covariance matrix $A$ at that state are

$$
B_i(x)=\sum_{j\ne i}q_{ij}(x_j-x_i),\qquad
A_{ii}(x)=c\,x_i(1-x_i),\qquad A_{ij}(x)=0\quad(i\ne j).
$$

**Generator notation (definitional).** Use the
[interacting Wright–Fisher generator](../../detecting-selection/sweeps-in-structured-populations/wf-generator.md)
with drift $B$ and $\rho_i=1/c$, so that the coefficient of the second derivative in coordinate $i$
is $A_{ii}/2$. This specifies all $d$ frequencies, without selection or mutation.

## Depends on

- [Jump moments for neutral copying between islands](island-copying-jump-moments.md)
- [Generator of the interacting Wright–Fisher diffusions](../../detecting-selection/sweeps-in-structured-populations/wf-generator.md)

## Sources

- R. A. Blythe, *Ordering in voter models on networks: Exact reduction to a single-coordinate diffusion*,
  J. Phys. A: Math. Theor. 43 (2010), 385003, [arXiv:1006.1557v2](https://arxiv.org/abs/1006.1557v2),
  §3, (6)–(7), (10)–(12), the time scaling and second-order term of (13); §4, pp. 8–9 (ancestral rates);
  §5, (24) and (31); §7.1, first paragraph (uniform rates). The coefficients above use the rescaled
  jump moments, with $q_{ij}$ for $m_{ij}$ and $c$ for each $c_i$.
