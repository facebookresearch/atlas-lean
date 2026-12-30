# Frequency moments and the ancestral pair on symmetric islands

Start the [neutral island diffusion](neutral-island-frequency-diffusion.md) at $x\in[0,1]^d$,
where $d\ge 2$, $q_{ij}=b/(d-1)$ for $i\ne j$, and $b,c>0$. For $t\ge 0$ let

$$
u_i(t)=\mathbb E_x[X_i(t)],\qquad
H_{ij}(t)=\mathbb E_x\big[X_i(t)(1-X_j(t))+(1-X_i(t))X_j(t)\big].
$$

Given the frequencies $X(t)$, make two independent draws, one from deme $i$ and one from deme $j$,
with replacement if $i=j$. The conditional probability of type $A$ in a draw from deme $k$ is $X_k(t)$.
The unconditional probability that the draws differ in type is $H_{ij}(t)$. The moments satisfy

$$
\begin{aligned}
\frac{d u_i}{dt}&=\sum_{j\ne i}q_{ij}(u_j-u_i),\\
\frac{d H_{ij}}{dt}&=\sum_{k\ne i}q_{ik}(H_{kj}-H_{ij})
  +\sum_{\ell\ne j}q_{j\ell}(H_{i\ell}-H_{ij})
  -c\,\mathbf 1_{\{i=j\}}H_{ii}.
\end{aligned}
$$

The operator on the right of the second equation is the backward operator for two labelled ancestors
before coalescence, taking the value of the test function after coalescence to be zero. Each ancestor
moves independently from $i$ to $k\ne i$ at rate $q_{ik}$. While both occupy the same deme, they
coalesce at rate $c$.

## Depends on

- [Neutral allele-frequency diffusion on symmetric islands](neutral-island-frequency-diffusion.md)
- [Factorization under the conditional kernel](../../../Probability/foundations/conditional-independence/factorization-under-the-conditional-kernel.md)

## Proof depends on

- [Jump moments for neutral copying between islands](island-copying-jump-moments.md)

## Sources

- R. A. Blythe, *Ordering in voter models on networks: Exact reduction to a single-coordinate diffusion*,
  J. Phys. A: Math. Theor. 43 (2010), 385003, [arXiv:1006.1557v2](https://arxiv.org/abs/1006.1557v2),
  §4, pp. 8–10, (18)–(19); §5, pp. 11–12, (24), (29) and the sampling interpretation immediately
  below it, (30)–(31); §7.1, p. 17, first paragraph. The rates here are symmetric; $H_{ij}$ denotes
  the source's $P_{ij}$.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  [author's final TeX version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), §1.2, p. 7,
  display after the proof of Theorem 1.3 (within-population heterozygosity with replacement).
