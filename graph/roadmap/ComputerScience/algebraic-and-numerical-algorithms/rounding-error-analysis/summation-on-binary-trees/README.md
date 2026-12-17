# Summation on binary trees: error bounds and reduction order

A reduction tree records which two operands are added at each step. Its height counts the largest number of rounded additions that any input passes through. A left-to-right sum of $n$ inputs has height $n-1$; pairwise summation takes only $\lceil\log_2 n\rceil$ stages. For one input there is no addition and no rounding error.

## The computation

- [Binary summation tree](summation-tree.md)
- [Pairwise summation order](pairwise-order.md)
- [Relative-error model for a rounded addition](addition-model.md)

The model excludes both overflow and underflow at **every** addition, including additions far from the root. For a bounded binary format, see [IEEE operations in the normal range](../../floating-point-rounding/ieee-operations-agree-with-rounding-in-the-normal-range.md) for a sufficient range condition and [the relative rounding error in that range](../../floating-point-rounding/exists-fl-eq-mul-one-add-of-normal.md). The tree bounds do not assign an error to an infinite result.

## Two height bounds

- [Deterministic error bound in terms of the partial sums and tree height](partial-sum-error-bound.md)
- [Expansion of the error over internal nodes](internal-node-errors.md)
- [Error recurrence at a rounded addition](node-error-recurrence.md)
- [Total magnitude of the exact partial sums](partial-sum-magnitudes.md)
- [Exponential height bound in terms of the inputs](exponential-height-bound.md)
- [Leaf weights in the proof of the exponential bound](leaf-weight-proof.md)

For each input $x_j$, let $P_j$ be the set of additions on the path from its leaf to the root. The path contains at most $h$ additions, where $h$ is the tree height. If the local rounding error at addition $v$ is $\delta_v$, distributing the factor $1+\delta_v$ over its two computed operands gives the root value as a weighted sum:

$$
\widehat s=\sum_{j=1}^n x_j w_j,\qquad w_j=\prod_{v\in P_j}(1+\delta_v).
$$

Subtracting $1$ from the product removes the empty-subset term. Each remaining term picks one $\delta_v$ from each factor indexed by a nonempty subset $S$ of the path. Since $|\delta_v|\le u$ at every addition,

$$
\begin{aligned}
w_j-1 &= \sum_{\varnothing\ne S\subseteq P_j}\prod_{v\in S}\delta_v,\\
|w_j-1| &\le \sum_{\varnothing\ne S\subseteq P_j}u^{|S|}
          =(1+u)^{|P_j|}-1\le (1+u)^h-1.
\end{aligned}
$$

For a singleton, the path is empty, its weight is one and the error is zero. In general, taking absolute values in $\widehat s-\sum_j x_j=\sum_j x_j(w_j-1)$ gives the first bound below:

$$
\left|\widehat s-\sum_{j=1}^n x_j\right|
\le \bigl((1+u)^h-1\bigr)\sum_{j=1}^n|x_j|
\le hu(1+u)^h\sum_{j=1}^n|x_j|.
$$

For the coefficient comparison, $(1+u)^h-1=u\sum_{0\le k<h}(1+u)^k$, and each of the $h$ terms is at most $(1+u)^h$. At $h=2$ and $u=1/10$, the coefficients are $21/100$ and $121/500$, respectively. Both multiply the sum of the absolute input values, not the absolute value of their sum.

Lange and Rump identify the first coefficient as the classical tree-height factor. Higham writes out the leaf weights for a perfect pairwise tree; the [leaf-weight proof obligation](leaf-weight-proof.md) concerns arbitrary tree shapes. Hallman and Ipsen obtain the second coefficient by a different argument, following the error from each **internal addition** to the root rather than following the weight of each input.

## Reduction order

A height limit is an accuracy contract, not a reproducibility contract. Trees of height at most $h$ can return different values on the same inputs while each respects the bound for $h$. To specify one result, fix the inputs at the leaves, the pairings, and the deterministic rounded addition (including precision and tie rule). Independent pairs may then run in parallel without changing any operand. MPI explicitly allows reordering in a reduction and advises applications that require a particular evaluation order to enforce it.

## Sources

- E. Hallman and I. C. F. Ipsen, [*Precision-aware deterministic and probabilistic error bounds for floating point summation*](https://doi.org/10.1007/s00211-023-01370-y), *Numerische Mathematik* **155** (2023), 83–119. [Authors' manuscript](https://ipsen.math.ncsu.edu/ps/Summation.pdf), also [arXiv:2203.15928v1](https://arxiv.org/abs/2203.15928v1), §§1.2–2.1.
- M. Lange and S. M. Rump, [*Sharp estimates for perturbation errors in summations*](https://doi.org/10.1090/mcom/3355), *Mathematics of Computation* **88** (2019), 349–368, §1 (classical tree-height factor).
- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* **14** (1993), 783–799, §3, p. 788 (pairwise summation).
- MPI Forum, [MPI 4.1, §7.9.1, “Reduce”](https://www.mpi-forum.org/docs/mpi-4.1/mpi41-report/node130.htm), evaluation order and advice to users.
