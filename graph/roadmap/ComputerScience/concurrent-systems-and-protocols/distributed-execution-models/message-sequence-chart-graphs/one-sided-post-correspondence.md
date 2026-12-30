# One-sided Post correspondence

An instance of one-sided Post correspondence is a Post correspondence list $(v_i,w_i)_{i=1}^r$ with $r\ge 1$, with pair $1$ designated as the initial pair. The entries are finite words, possibly empty, over a common finite alphabet. A solution is a finite sequence $i_1,\ldots,i_m$ with $m\ge 1$, $i_1=1$, and $1\le i_j\le r$ for every $j$. Repetition is allowed, including further uses of pair $1$. The concatenations $v_{i_1}\cdots v_{i_m}$ and $w_{i_1}\cdots w_{i_m}$ must be equal. At every $1\le j\le m$, the right concatenation $w_{i_1}\cdots w_{i_j}$ must be a prefix of the left concatenation $v_{i_1}\cdots v_{i_j}$, meaning that the left concatenation is the right one followed by some possibly empty word. The decision problem asks whether a solution exists.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034, Section 3.1, proof of Theorem 1, immediately after equation (1), authors' manuscript p. 9.
