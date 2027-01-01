# First column of the fundamental matrix of a stage model

Let $n\ge1$, with classes numbered from $0$, and let $T$ be the real $n\times n$ matrix with $T_{jj}=p_j\in[0,1)$, $T_{j+1,j}=s_j\ge0$ for $0\le j<n-1$, and all other entries $0$. Then $I-T$ is invertible, its inverse $N=(I-T)^{-1}=(\nu_{ij})$ has nonnegative entries, the spectral radius of $T$ is less than $1$, and

$$
\nu_{j0}=\frac{s_0s_1\cdots s_{j-1}}{(1-p_0)(1-p_1)\cdots(1-p_j)}\qquad(0\le j<n),
$$

where the empty product in the numerator for $j=0$ is $1$.

The numbers $p_j$ and $s_j$ are coefficients of a matrix here. In Usher models they are the probabilities that an individual of the class $j$ stays in its class and that it moves to the next one, and then also $p_j+s_j\le1$. The formula does not need this condition.

## Depends on

- [Fundamental matrix](markov-chain-life-cycle-models/fundamental-matrix.md)

## Proof depends on

- [A nonnegative inverse of I − B forces ρ(B) < 1](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md)

## Expansion

Compare the formula with a published account of stage-structured matrix population models.

## Sources

- S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting effects of unobserved heterogeneity and individual stochasticity in the life history of the southern fulmar", *Journal of Animal Ecology* (2018), Section 3.4.1, Eq. (4), <https://doi.org/10.1111/1365-2656.12752>: background, for the fundamental matrix of a stage model.
- The formula for the first column and its proof are derived here.
