# Packing preserves closed semilinear separation

Consider the [nine word matrices](word-matrices.md) $M_1,\ldots,M_9$ with initial point $x=(0,1,1)$ and target $y=(0,0,0)$. Write $E_j$ for insertion into block $j$ and $S,P$ for the [shift and apply matrices](shift-and-apply.md). A closed separator here is a topologically closed semilinear set containing the initial point, mapped into itself by every matrix of the instance and excluding the target. Its defining linear inequalities have real algebraic coefficients.

The nine-matrix instance has a closed separator in $\mathbb{R}^3$ if and only if the instance with matrices $S,P$, initial point $E_0x$ and target $E_0y$ has one in $\mathbb{R}^{27}$. More precisely, the transfers in the two directions are as follows:

- From a closed separator $I$ for the nine matrices, take the union of its nine block copies:

    $$
    J=\bigcup_{j=0}^{8}\{E_j z:z\in I\}.
    $$

- From a closed separator $J$ for $S,P$, take the section in block zero:

    $$
    I=\{z\in\mathbb{R}^3:E_0 z\in J\}.
    $$

## Depends on

- [Nine word matrices for infinite Post correspondence](word-matrices.md)
- [Encoding nine matrices by a shift and an apply matrix](shift-and-apply.md)
- [Semilinear sets in real space](../invariants-of-loops/is-semilinear.md)
- [Closed separating invariants](../invariants-of-loops/has-closed-separating-invariant.md)

## Proof depends on

None.

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), §2.2 (pp. 5–6) and §4.2 (p. 13), both directions of the proof of Theorem 9.
