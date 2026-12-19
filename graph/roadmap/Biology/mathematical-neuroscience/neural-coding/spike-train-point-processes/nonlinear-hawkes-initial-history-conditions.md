# Initial-history conditions for nonlinear Hawkes stability

**Definition (Brémaud–Massoulié, Theorem 7, p. 1585, conditions (i′)–(iii′)).** Let $d\ge 1$ be an integer. For $1\le j\le d$, let $H_j$ be a random locally finite counting measure on $(-\infty,0]$ recording the initial history of component $j$. For $1\le i,j\le d$, let $h_{ij}:(0,\infty)\to\mathbb{R}$ be an integrable signed kernel from component $j$ to component $i$, extended by zero on $(-\infty,0]$. For each $a>0$ and $t\ge 0$, define the absolute contribution of the initial history over the window ending at $t$ by

$$
\varepsilon_a(t)=\sum_{i,j=1}^{d}\int_{t-a}^{t}\int_{(-\infty,0]} |h_{ij}(s-u)|\,H_j(du)\,ds.
$$

The history conditions are:

- **(i′)** For every $a>0$, $\sup_{t\ge 0}\varepsilon_a(t)<\infty$ and $\varepsilon_a(t)\to 0$ as $t\to\infty$, almost surely.
- **(ii′)** For every $a>0$, $\sup_{t\ge 0}\mathbb{E}[\varepsilon_a(t)]<\infty$ and $\mathbb{E}[\varepsilon_a(t)]\to 0$ as $t\to\infty$.
- **(iii′)** The total absolute contribution of the initial history over all future times is finite almost surely:

$$
\sum_{i,j=1}^{d}\int_0^\infty\int_{(-\infty,0]} |h_{ij}(t-u)|\,H_j(du)\,dt<\infty.
$$

In Theorem 7, (i′) and (ii′) are alternative history hypotheses for convergence in distribution. For convergence in total variation, the theorem uses (iii′) together with the kernel first-moment condition $\int_0^\infty t\,|h_{ij}(t)|\,dt<\infty$ for every $1\le i,j\le d$.

## Depends on

- [Conditional intensity function and spike-train point-process log-likelihood](conditional-intensity-and-spike-train-likelihood.md)

## Sources

- P. Brémaud and L. Massoulié, “Stability of nonlinear Hawkes processes,” *Annals of Probability* 24(3) (1996), 1563–1588, statement of Theorem 7, p. 1585, conditions (i′)–(iii′) and equation (32). <https://doi.org/10.1214/aop/1065725193>
