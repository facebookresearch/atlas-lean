# Net reproductive number of a matrix model with one newborn class

Let $T$ be a real $n \times n$ matrix, $n \ge 1$, with nonnegative entries and spectral radius less than $1$, with rows and columns numbered from $0$. Let $F$ be the matrix whose first row is $(f_0, \dots, f_{n-1})$ with $f_j \ge 0$ and whose other entries are $0$: all newborns enter the class $0$. Let $N = (I - T)^{-1} = (\nu_{ij})$. Then

$$
R_0 = \rho(F N) = \sum_{j=0}^{n-1} f_j\, \nu_{j0} .
$$

Suppose in addition that an individual can only stay in its class, with the coefficient $p_j \in [0, 1)$, or move to the next one, with the coefficient $s_j \ge 0$; that is, $T_{jj} = p_j$, $T_{j+1, j} = s_j$, and all other entries of $T$ are $0$, as in Usher models. Then the spectral radius of $T$ is less than $1$, and

$$
R_0 = \sum_{j=0}^{n-1} f_j\, \frac{s_0 s_1 \cdots s_{j-1}}{(1 - p_0)(1 - p_1) \cdots (1 - p_j)} .
$$

If all $p_j$ are $0$, then $F + T$ is the [Leslie matrix](../leslie-matrix-model/leslie-matrix.md), and $R_0 = \sum_j f_j l_j$ with the [survivorship](../leslie-matrix-model/survivorship.md) $l_j = s_0 \cdots s_{j-1}$.

## Depends on

- [Fundamental matrix](markov-chain-life-cycle-models/fundamental-matrix.md)
- [Leslie matrix](../leslie-matrix-model/leslie-matrix.md)
- [Survivorship](../leslie-matrix-model/survivorship.md)

## Proof depends on

- [A nonnegative inverse of I − B forces ρ(B) < 1](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md), for the nonnegative entries of $N$
- [Spectral radius of a rank-one matrix](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-radius-eigenvalue-location-and-spectral-variation/spectral-radius-vec-mul-vec.md), for $\rho(FN)$: only the first row of $FN$ can be different from $0$
- [First column of the fundamental matrix of a stage model](first-column-of-the-fundamental-matrix-of-a-stage-model.md), for the second formula

## Expansion

The spectral radius of $FN$ and the first column of $N$ for the stage model have pages of their own. It remains to compare the two formulas with a published account of matrix population models.

## Related topics

- [Cushing–Zhou net reproductive number for matrix models](cushing-zhou-net-reproductive-number-theorem-for-matrix-models-1-iff-r.md)
- [Occupancy times from the fundamental matrix](markov-chain-life-cycle-models/occupancy-times-and-longevity-from-the-fundamental-matrix.md): the entry $\nu_{j0}$ as an expected time spent in the class $j$
- [Discrete Euler–Lotka equation](../leslie-matrix-model/sum-fertility-mul-survivorship-div-pow-e.md)

## Sources

- ATLAS, [Leslie matrix](../leslie-matrix-model/leslie-matrix.md) and [Fundamental matrix](markov-chain-life-cycle-models/fundamental-matrix.md), for the definitions only. The main result is derived here.
