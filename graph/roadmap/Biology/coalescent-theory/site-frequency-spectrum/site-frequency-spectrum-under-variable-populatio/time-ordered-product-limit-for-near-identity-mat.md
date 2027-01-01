# Time-ordered product limit for near-identity matrices

Let $\mathcal A$ be a real Banach algebra with $\|1\|=1$. In the matrix case, $\mathcal A$ is the algebra of $d \times d$ real matrices with the operator norm, $d \ge 1$, and $1=I$.

Let $t \ge 0$ and $Y_M,Y : \mathbb R \to \mathcal A$ for $M \in \mathbb N$. Suppose $Y_M \to Y$ uniformly on $[0,t]$ and $Y$ is bounded there and continuous relative to $[0,t]$ except at finitely many points.

Let $\Phi : \mathbb R \to \mathcal A$ be a time-ordered exponential of $Y$ on $[0,t]$: $\Phi$ is continuous on $[0,t]$, the function $r \mapsto \Phi(r)Y(r)$ is integrable there, and

$$\Phi(s)=1+\int_0^s \Phi(r)Y(r)\,dr \qquad (0 \le s \le t).$$

Then the [grid products](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/time-ordered-products-and-the-time-ordered-expon/grid-prod.md) converge in norm:

$$\prod_{0 \le g < tM} \Bigl(1 + \frac{1}{M}\,Y_M(g/M)\Bigr) \longrightarrow \Phi(t) \qquad (M \to \infty).$$

The factors are ordered from left to right by increasing integer $g$. At $t=0$ the empty product is $1$.

For $Y_M=Y$, see the limits for [a constant coefficient](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/time-ordered-products-and-the-time-ordered-expon/tendsto-grid-prod-const.md) and [two constant pieces](../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/time-ordered-products-and-the-time-ordered-expon/tendsto-grid-prod-piecewise.md).

## Sources

- R. C. Griffiths and S. Tavaré, Sampling theory for neutral alleles in a varying environment, *Philos. Trans. R. Soc. Lond. B* 344 (1994), 403–410, <https://pubmed.ncbi.nlm.nih.gov/7800710/> (motivation from variable population size).
