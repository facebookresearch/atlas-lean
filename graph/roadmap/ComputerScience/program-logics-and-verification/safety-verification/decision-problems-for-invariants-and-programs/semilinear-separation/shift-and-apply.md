# Encoding nine matrices by a shift and an apply matrix

Let $M_1,\ldots,M_9$ and $x,y$ be the [word matrices and points](word-matrices.md) of the reduction from infinite Post correspondence. Split $\mathbb{R}^{27}$ into nine consecutive blocks of length three, numbered $0$ through $8$. For $z\in\mathbb{R}^3$, write $E_j z$ for the vector with $z$ in block $j$ and zeros elsewhere.

Define two $27\times27$ matrices $S$ and $P$ by their action on each block:

$$
S E_j z = E_{(j+1)\bmod 9} z, \qquad
P E_j z = E_0(M_{j+1}z) \qquad (0\le j\le 8).
$$

Thus $S$ shifts the blocks cyclically. The first block row of $P$ is $(M_1,\ldots,M_9)$ and all other rows vanish. The encoded instance uses $S,P$ with initial point $E_0x$ and target $E_0y$.

## Depends on

- [Nine word matrices for infinite Post correspondence](word-matrices.md)
- [Instance of the semilinear invariant problem](../invariants-of-loops/instance.md)

## Proof depends on

None.

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), §4.2 (p. 13), block matrices $M_s,M_p$, shifts and encoded points in the proof of Theorem 9.
