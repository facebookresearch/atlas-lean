# Mirror averaging with uniform initial weights

Let $M\ge 2$ and $n\ge 1$ be integers, $\beta>0$, and $Q$ a measurable real loss on $\mathcal Z\times\Delta_M$, where $\mathcal Z$ is a measurable space and $\Delta_M$ is the simplex of nonnegative vectors in $\mathbb R^M$ with coordinate sum one. Write $e_j$ for its $j$th coordinate vertex.

For observations $Z_1,\ldots,Z_{n-1}$ in $\mathcal Z$, form a weight vector $w_i$ from each prefix of length $0\le i<n$:

$$
S_{ij}=\sum_{r=1}^{i}Q(Z_r,e_j),\qquad
w_{ij}=\frac{\exp(-S_{ij}/\beta)}{\sum_{k=1}^M\exp(-S_{ik}/\beta)}.
$$

The empty prefix has $S_{0j}=0$ and $w_{0j}=1/M$. The mirror average is $\widehat\theta_n=n^{-1}\sum_{i=0}^{n-1}w_i$. For $n=1$ it is just $w_0$.

## Depends on

- [Weight vectors of the standard simplex](../../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md)

## Proof depends on

None.

## Sources

- A. Juditsky, P. Rigollet and A. B. Tsybakov, *Learning by mirror averaging*, Annals of Statistics 36 (2008), [electronic reprint, arXiv:math/0511468v4](https://arxiv.org/pdf/math/0511468v4), §1, pp. 1–2 (loss and simplex), §3, (3.2)–(3.4) and the weights below (3.4), p. 6 (updates and average), and (4.2), p. 9 (initial weights).
- A. S. Dalalyan and A. B. Tsybakov, *Mirror averaging with sparsity priors*, Bernoulli 18 (2012), [electronic reprint, arXiv:1003.1189v4](https://arxiv.org/pdf/1003.1189v4), §3, pp. 4–5, through (1) (empty prefix weighted by the prior; here uniform, with $n-1$ observations).
