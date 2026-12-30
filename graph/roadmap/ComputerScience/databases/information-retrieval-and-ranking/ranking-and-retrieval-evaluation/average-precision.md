# Average precision for one information need

Let $D$ be a finite set of candidate documents, $R\subseteq D$ the relevant documents for one information need, and $(d_1,\ldots,d_m)$ a ranked list of distinct members of $D$. The list need not exhaust $D$. For $d\in R$ put

$$
P(d)=\begin{cases}
|R\cap\{d_1,\ldots,d_j\}|/j & \text{if }d=d_j,\quad 1\le j\le m,\\
0 & \text{if }d\text{ is not retrieved}.
\end{cases}
$$

For $R\ne\varnothing$, **average precision** is

$$
\operatorname{AP}(R;d_1,\ldots,d_m)=\frac{1}{|R|}\sum_{d\in R} P(d).
$$

The denominator counts all relevant documents, including those not returned. An empty ranking scores zero. For $R=\varnothing$ adopt the convention $\operatorname{AP}=0$ here.

## Depends on

- [Precision at a cutoff](precision-at-a-cutoff/precision-at.md)

## Proof depends on

None.

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008), online edition (2009), §8.4, equation (8.8), p. 160 (not read; unverified).
