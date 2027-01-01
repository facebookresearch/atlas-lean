# Hitting and escaping a lineage count before absorption

Let $\rho>0$ be real and $m,k\ge 2$ be integers. Let $X=(X_r)_{r\ge 0}$ be the
[stopped jump chain](recombination-line-count-jump-chain.md) with recombination parameter $\rho$.
Write $\mathbb P_i$ for its law starting at $i\ge 2$. Let $H_k$ be the first index $r\ge 0$
with $X_r=k$, and $H_k^+$ the first such index $r\ge 1$. A missing visit has index $\infty$.
For integers $i\ge 1$ put

$$
\phi(i)=\sum_{j=2}^{i}\frac{(j-2)!}{\rho^{j-2}},\qquad \phi(1)=0.
$$

The probability of ever visiting $k$ is

$$
\mathbb P_m(H_k<\infty)=
\begin{cases}
1 & k\le m,\\
\phi(m)/\phi(k) & k>m.
\end{cases}
$$

Starting at $k$, the probability of never returning to $k$ is

$$
\mathbb P_k(H_k^+=\infty)=
\frac{k-1}{\rho+k-1}\left(1-\frac{\phi(k-1)}{\phi(k)}\right).
$$

## Depends on

- [Stopped jump chain of the ancestral line count with recombination](recombination-line-count-jump-chain.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Markov property of the path law](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-property-full.md)

## Sources

- Rick Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf#page=113), 2nd ed., Springer (2008), §3.4, proof of Theorem 3.10, pp. 103–104 (the function $\phi$ and the displays for first visits and first returns on p. 104).
