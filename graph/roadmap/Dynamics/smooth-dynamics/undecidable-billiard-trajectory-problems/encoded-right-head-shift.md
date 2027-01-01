# Affine formula for moving an encoded tape head right

For every finitely supported binary tape $t$ and every integer head position $k$, moving the head one cell to the right without changing the tape acts on the [tape-and-head code](cantor-tape-and-head-encoding.md) by

$$
x_{t,k+1}=\begin{cases}
3x_{t,k},&k<0,\\
\dfrac{x_{t,k}}{3}+\dfrac{2}{3},&k\ge0.
\end{cases}
$$

The two branches correspond to whether the head position before the move is negative or nonnegative.

## Depends on

- [Cantor encoding of a binary tape and its head position](cantor-tape-and-head-encoding.md)

## Proof depends on

None.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), e2614500123, doi:10.1073/pnas.2614500123; arXiv:2512.19156v5, Section 3.2, proof of Lemma 1, p. 11.
