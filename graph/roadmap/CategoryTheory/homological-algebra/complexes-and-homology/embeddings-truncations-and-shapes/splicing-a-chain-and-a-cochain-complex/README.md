# Splicing a chain and a cochain complex

In a category with zero morphisms let $K$ be a chain complex and $L$ a cochain complex, both indexed by the natural numbers. A connector consists of an arrow $u:K_0\to L^0$. Set $d_K:K_1\to K_0$ and $d_L:L^0\to L^1$ to be the adjacent differentials. The two required equations are $u\circ d_K=0$ and $d_L\circ u=0$.

## Idea

Joining the two ends creates two new pairs of consecutive differentials. Checking just one of the two composites would not produce a complex.

## Statements

- [Splicing a chain and a cochain complex — definition](statement.md) (`CochainComplex.ConnectData`)
