# Relaxed Post correspondence

An instance of relaxed Post correspondence is a Post correspondence list $(v_i,w_i)_{i=1}^r$ with $r\ge 1$, whose entries are finite words, possibly empty, over a common finite alphabet. A solution consists of a finite sequence $i_1,\ldots,i_m$ with $m\ge 1$ and $1\le i_j\le r$, together with two independently chosen words $x_j,y_j\in\{v_{i_j},w_{i_j}\}$ at each position $j$. There is no prescribed first index, and indices may repeat. The final words $x_1\cdots x_m$ and $y_1\cdots y_m$ must be equal, but $x_j\ne y_j$ as words at some position. For each $1\le j\le m$, $y_1\cdots y_j$ must be a prefix of $x_1\cdots x_j$, allowing equality. Here a prefix is a word obtained by deleting zero or more letters from the end. The decision problem asks whether a solution exists.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034, Section 3.1, definition immediately before Lemma 2, authors' manuscript p. 9.
