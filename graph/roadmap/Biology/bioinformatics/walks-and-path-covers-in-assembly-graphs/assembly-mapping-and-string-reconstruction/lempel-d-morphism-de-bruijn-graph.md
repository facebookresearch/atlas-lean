# Lempel's D-morphism of de Bruijn graphs

The map sending a binary word to its sequence of sums of adjacent letters modulo 2 is a two-to-one homomorphism from the de Bruijn graph of order n onto that of order n − 1, which lifts cycles and yields recursive constructions of de Bruijn sequences.

Let $B(2,n)$ be the binary de Bruijn graph of order $n\ge2$, with vertex set $\{0,1\}^n$ and an edge $a_1\cdots a_n\to a_2\cdots a_{n+1}$. Define $D:\{0,1\}^n\to\{0,1\}^{n-1}$ by $D(a_1\cdots a_n)=(a_1\oplus a_2)(a_2\oplus a_3)\cdots(a_{n-1}\oplus a_n)$.

**Theorem (Lempel, 1970).** Under the hypotheses above, $D$ maps edges of $B(2,n)$ to edges of $B(2,n-1)$, every vertex of $B(2,n-1)$ has exactly two preimages, which are complementary words, and for a cycle $C$ of length $L$ in $B(2,n-1)$ the set $D^{-1}(C)$ of edges mapping to edges of $C$ forms:

$$
D^{-1}(C)=\begin{cases}\text{one cycle of length }2L, & \text{if the cycle sequence of }C\text{ has an odd number of }1\text{s},\\ \text{two disjoint cycles of length }L, & \text{otherwise.}\end{cases}
$$

For $n\ge3$, a de Bruijn cycle of order $n-1$ has $2^{n-2}$ ones, an even number, so it lifts to two disjoint cycles covering $B(2,n)$, which can be joined into a de Bruijn sequence of order $n$. For $n=2$ the order-one cycle $01$ has a single $1$ and lifts directly to one cycle of length $4$, a de Bruijn sequence of order $2$.

## Depends on

- [De Bruijn sequence of order `n`](../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/is-de-bruijn.md)

## Proof depends on

- [De Bruijn sequence of order `n`](../../../../Combinatorics/combinatorics-on-words/finite-words/de-bruijn-sequences/is-de-bruijn.md)
- [De Bruijn multigraph of a string](../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/de-bruijn-edges.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. de Bruijn graphs and feedback shift registers.
2. The D-morphism and its lifting properties for cycles.
3. Recursive construction of de Bruijn sequences of order n from order n-1.

## Sources

- [A. Lempel, *On a Homomorphism of the de Bruijn Graph and its Applications to the Design of Feedback Shift Registers*, IEEE Transactions on Computers (1970)](https://doi.org/10.1109/t-c.1970.222859)
