# Time-ordered product limit for near-identity matrices

Let $\mathcal A$ be a complete normed real algebra with $\|1\| = 1$, for example the $d \times d$ real matrices with the operator norm. Let $t \ge 0$, and let $Y_M$ ($M \in \mathbb N$) and $Y$ be functions from $\mathbb R$ to $\mathcal A$ such that $Y$ is bounded on $[0, t]$ and piecewise continuous there (continuous within $[0, t]$ outside a finite set), and $Y_M \to Y$ uniformly on $[0, t]$. Let $U$ be the time-ordered exponential of $Y$ on $[0, t]$: $U$ is continuous on $[0, t]$, $r \mapsto U(r)Y(r)$ is integrable on $[0, t]$, and

$$U(s) = 1 + \int_0^s U(r)\,Y(r)\, dr \qquad (0 \le s \le t),$$

the integral form of $U' = UY$, $U(0) = 1$; one writes $U(t) = \mathcal{T} \exp\bigl(\int_0^t Y(s)\, ds\bigr)$. Then, as $M \to \infty$,

$$\prod_{g < tM} \Bigl(1 + \frac{1}{M}\, Y_M(g/M)\Bigr) \to U(t),$$

the product running over the natural numbers $g < tM$, with the factors in the order of increasing $g$ from left to right.

## Sources

- R. C. Griffiths and S. Tavaré, Sampling theory for neutral alleles in a varying environment, *Philos. Trans. R. Soc. Lond. B* 344 (1994), 403–410, <https://pubmed.ncbi.nlm.nih.gov/7800710/> (motivation from variable population size).
