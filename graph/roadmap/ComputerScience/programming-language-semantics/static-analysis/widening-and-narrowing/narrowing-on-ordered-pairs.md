# Narrowing on ordered pairs of bounds

Let $(D,\le)$ be a partially ordered set. A *narrowing* in the following sense is an operation $a\mathbin{\Delta}b$ with values in $D$, defined for pairs $a,b\in D$ with $b\le a$ and subject to two conditions:

- It interpolates: $b\le a\mathbin{\Delta}b\le a$ for every such pair.
- There are no sequences $(a_n)_{n\ge 0}$ and $(b_n)_{n\ge 0}$ in $D$ for which, at every index $n$, both $b_n\le a_n$ and $a_{n+1}=a_n\mathbin{\Delta}b_n<a_n$ hold.

The second condition compares each new input $b_n$ with the current bound $a_n$, not with the previous input.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

Definition only.

## Sources

- G. Amato, F. Scozzari, H. Seidl, K. Apinis and V. Vojdani, [*Efficiently intertwining widening and narrowing*](https://www.sci.unich.it/~amato/papers/scp16.pdf), Science of Computer Programming 120 (2016), §2, p. 6 of the accepted manuscript, for interpolation and the restriction on strictly decreasing runs.
- G. Amato, S. Di Nardo Di Maio, M. C. Meo and F. Scozzari, [*Descending chains and narrowing on template abstract domains*](https://www.sci.unich.it/~amato/papers/actainf16.pdf), Acta Informatica 55 (2018), §1, pp. 4–5 of the accepted manuscript, for the domain of the operation.
