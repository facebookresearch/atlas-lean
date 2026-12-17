# Cantor encoding of a binary tape and its head position

Let $t=(t_n)_{n\in\mathbb Z}$ be a binary tape, meaning that $t_n\in\{0,1\}$ for every $n$ and only finitely many entries are nonzero. Set $I=[0,1]$. Encode the tape by interleaving the cells $0,-1,1,-2,2,\ldots$ as ternary digits, using digit $2t_n$ for cell $n$:

$$
x_t=2\sum_{n=0}^{\infty}t_n3^{-(2n+1)}+2\sum_{n=1}^{\infty}t_{-n}3^{-2n}.
$$

For a head position $k\in\mathbb Z$, define the affine map $\tau_k:I\to I$ by

$$
\tau_k(x)=\begin{cases}
3^{-(1-k)}(1+x),&k<0,\\
1+3^{-(1+k)}(x-2),&k\ge0.
\end{cases}
$$

The code of the pair $(t,k)$ is $x_{t,k}=\tau_k(x_t)\in\mathbb Q\cap I$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), e2614500123, doi:10.1073/pnas.2614500123; arXiv:2512.19156v5, Section 3.1, p. 10.
