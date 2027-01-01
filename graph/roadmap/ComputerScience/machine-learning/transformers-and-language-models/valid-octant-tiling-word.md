# Valid octant tiling words

Let $S$ be a finite nonempty set of tiles, let $H,V\subseteq S\times S$ be the horizontal and vertical matching relations, and choose $t_I,t_F\in S$, not necessarily distinct. A nonempty word over $S$ is a valid octant tiling word if, for some integer $k\ge 0$, its letters can be indexed as $t_{r,c}$ for $0\le c\le r\le k$, in order of increasing $r$ and then increasing $c$. The first and last letters must satisfy $t_{0,0}=t_I$ and $t_{k,k}=t_F$. The matching conditions are $(t_{r,c},t_{r,c+1})\in H$ for $0\le c<r\le k$ and $(t_{r,c},t_{r+1,c})\in V$ for $0\le c\le r<k$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Marco Sälzer, Eric Alsmann and Martin Lange, "Transformer Encoder Satisfiability: Complexity and Impact on Formal Reasoning", ICLR (2025), arXiv:2405.18548v3, Section 4, conditions (a)–(d), p. 6.
