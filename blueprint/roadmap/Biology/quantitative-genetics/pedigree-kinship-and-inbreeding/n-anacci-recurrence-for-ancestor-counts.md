# n-anacci recurrence for ancestor counts

Under Lachance's model, where every mating is between nth cousins, this page asks whether the number of distinct ancestors of an individual t generations back can be computed by a Fibonacci-like recurrence that sums earlier terms, rather than by the doubling-minus-duplicates recurrence of the model.

**Model.** In a large biparental population with equal sex ratio, every mating is between $n$th cousins ($n\ge0$; $n=0$ is sibling mating), so each mating pair shares one ancestral pair $g=n+1$ generations earlier. Let $A_t$ be the number of distinct genealogical ancestors of an individual $t$ generations back (Lachance's model). Then

$$A_t=\begin{cases}2^t,&0\le t\le g,\\ 2A_{t-1}-A_{t-g},&t\ge g+1,\end{cases}$$

since each new generation doubles the ancestors except that the pairs shared by cousin matings $g$ generations earlier are counted only once. An $n$-anacci recurrence makes each term the sum of the $n$ terms before it.

**Proposition.** For $g\ge2$ the sequence also satisfies $A_t=2^t$ for $0\le t\le g$ and

$$A_t=\sum_{i=1}^{g-1}A_{t-i}+2,\qquad t\ge g+1,$$

an inhomogeneous $n$-anacci recurrence with $n=g-1$.

## Proof idea

Subtracting the recursion at $t$ and $t-1$ shows that $A_t-A_{t-1}=A_{t-1}-A_{t-g}$, and telescoping the original recursion over $g-1$ steps yields the $n$-anacci form, the constant $2$ coming from the initial segment $2^t$.

## Sources

- E. Heinrich Mora and N. A. Rosenberg, "An $n$th-cousin mating model and the $n$-anacci numbers", The Fibonacci Quarterly 64 (2026), 270–280, <https://doi.org/10.1080/00150517.2025.2581296>. Numbering as in the preprint arXiv:2506.16577v1, <https://arxiv.org/abs/2506.16577v1>: Proposition 1 (Section 3).
