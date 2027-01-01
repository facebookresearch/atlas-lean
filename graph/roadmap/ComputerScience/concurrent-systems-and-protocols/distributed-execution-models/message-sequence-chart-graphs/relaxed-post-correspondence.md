# Relaxed Post correspondence

An instance of relaxed Post correspondence is a finite indexed list $\Delta=((v_i,w_i))_{i=1}^r$ with $r\ge 1$, where each component is a finite word, possibly empty, over a finite alphabet. A solution consists of an integer $m\ge 1$, indices $i_1,\ldots,i_m$ with $1\le i_j\le r$, and two choices $x_j,y_j\in\{v_{i_j},w_{i_j}\}$ for each $1\le j\le m$. The concatenations $x_1\cdots x_m$ and $y_1\cdots y_m$ must be equal. For each $1\le j\le m$, the word $y_1\cdots y_j$ must be a prefix of $x_1\cdots x_j$, allowing equality. At least one position must satisfy $x_j\ne y_j$ as words. The decision problem asks whether a solution exists.

## Depends on

- [The Post correspondence problem](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp.md)

## Proof depends on

None.

## Sources

- Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC graphs", Theoretical Computer Science 331(1):97–114 (2005), doi:10.1016/j.tcs.2004.09.034; authors' manuscript, Section 3.1, definition preceding Lemma 2, p. 9.
