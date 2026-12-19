# Type declaration hierarchies in D<:

Let $L$ be a finite list of $D_{<:}$ types and $T$ a $D_{<:}$ type. The type declaration hierarchy $h(L,T)$ has the elements of $L$ as successive lower bounds, from the outside in, and ends in $T$. Its defining equations are

$$
h([],T)=T,\qquad h(B::L,T)=\{A:B..h(L,T)\},
$$

where $B::L$ prepends $B$ to $L$ and $A$ is the type label.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)

## Proof depends on

None.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.6, Definition 11, p. 9:10 (notation $\mathrm{tdh}$).
