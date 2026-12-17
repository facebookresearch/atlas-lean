# Cantor encoding of a binary tape and its head position

Let $I=[0,1]$. A tape is a function $t:\mathbb Z\to\{0,1\}$ with $t_n=0$ for all but finitely many $n$, where $t_n=t(n)$. Define the digit index $j(n)=2n+1$ for $n\ge 0$ and $j(n)=-2n$ for $n<0$. Set $x_t=2\sum_{n\in\mathbb Z}t_n3^{-j(n)}$. For a head position $k\in\mathbb Z$, define the affine map $\tau_k:I\to I$ by

$$
\tau_k(x)=\begin{cases}
3^{-(1-k)}(1+x),& k<0,\\
1+3^{-(1+k)}(x-2),& k\ge 0.
\end{cases}
$$

The code of $(t,k)$ is the rational point $x_{t,k}=\tau_k(x_t)$, and the interval for head position $k$ is $I_k=\tau_k(I)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Miranda and I. Ramos, "Two-dimensional billiards are Turing complete", Proceedings of the National Academy of Sciences of the United States of America 123 (2026), e2614500123, doi:10.1073/pnas.2614500123; arXiv:2512.19156v5, Section 3.1, p. 10.
