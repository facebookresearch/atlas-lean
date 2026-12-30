# Nine word matrices for infinite Post correspondence

Take nine pairs $(u_i,v_i)$, $1 \le i \le 9$, of nonempty finite words over $\{0,2\}$. These are the data for the version of [infinite Post correspondence](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md) used in the reduction: one asks for an infinite sequence of indices $i_1,i_2,\ldots$ with $u_{i_1}u_{i_2}\cdots=v_{i_1}v_{i_2}\cdots$.

For a finite word $w=w_1\cdots w_\ell$ of length $\ell$ over $\{0,2\}$, put

$$
[w]=\sum_{j=1}^{\ell} w_j 4^{1-j}.
$$

The associated instance of the semilinear invariant problem has initial point $x=(0,1,1)$, target $y=(0,0,0)$ and the following nine matrices, where $|w|$ denotes word length:

$$
M_i=\begin{pmatrix}
1 & [u_i] & -[v_i] \\
0 & 4^{-|u_i|} & 0 \\
0 & 0 & 4^{-|v_i|}
\end{pmatrix}.
$$

## Depends on

- [The infinite Post correspondence problem](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem.md)
- [Instance of the semilinear invariant problem](../invariants-of-loops/instance.md)

## Proof depends on

None.

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), §4.1 (pp. 10–11), definition of the word encoding, the display defining $M_i$ and the choice of $x,y$ in the proof of Theorem 8.
