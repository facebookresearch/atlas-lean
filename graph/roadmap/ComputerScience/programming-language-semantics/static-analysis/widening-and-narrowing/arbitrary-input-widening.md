# Widening for arbitrary input sequences

Let $(D,\le)$ be a partially ordered set. A binary operation $\nabla$ on $D$ is a *widening for arbitrary input sequences* if it meets both requirements below.

- For all $a,b\in D$, both $a\le a\mathbin{\nabla}b$ and $b\le a\mathbin{\nabla}b$ hold.
- Given any sequence $(b_n)_{n\ge 0}$ in $D$, set $a_0=b_0$ and $a_{n+1}=a_n\mathbin{\nabla}b_{n+1}$. There is an index $N\ge 0$ such that $a_n=a_N$ for every $n\ge N$. The inputs $b_n$ need not be increasing.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

Definition only.

## Sources

- G. Gange, J. A. Navas, P. Schachte, H. Søndergaard and P. J. Stuckey, [*Dissecting Widening: Separating Termination from Information*](https://jorgenavas.github.io/papers/isolated-widening-APLAS19.pdf), APLAS 2019, §2, Definition 1 for the two bounds and (3) for the stronger sequence condition, pp. 3–4 of the authors' copy.
