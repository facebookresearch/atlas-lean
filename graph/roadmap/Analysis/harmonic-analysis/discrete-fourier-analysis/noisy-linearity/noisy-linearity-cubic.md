# The noisy acceptance bias is a weighted cubic Walsh moment

Suppose $f$ takes only the two real signs on the $n$-dimensional sign cube. Choose two independent
uniform query points and independently flip coordinates of their product at rate $p\in[0,1]$
for the third query. Twice the probability of multiplicative agreement minus one is the sum of
$\widehat f(S)^3(1-2p)^{|S|}$ over coordinate sets $S$, using uniform Walsh normalization.
This includes the two deterministic noise endpoints and the zero-dimensional cube.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §19.3, Lemma 19.12, p. 392, <https://theory.cs.princeton.edu/complexity/book.pdf>. The lemma gives a lower bound at small positive noise; the exact identity for every $p\in[0,1]$ is proved here.
