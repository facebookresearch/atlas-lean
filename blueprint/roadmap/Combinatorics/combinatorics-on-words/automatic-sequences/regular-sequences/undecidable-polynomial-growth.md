# At least polynomial growth of a regular sequence is undecidable

Fix $k\ge 2$ and a ring $S$ with $\mathbb Q\subseteq S\subseteq\mathbb A$, the real algebraic numbers. No algorithm decides, given a $k$-regular sequence $f$ by a finite representation over $S$, whether there is a real $\sigma>0$ such that $f\notin O(n^\sigma)$. With the one-sided convention of §3, this means

$$
\exists\sigma>0\quad\forall C>0\quad\forall N\quad\exists n\ge N:\quad f(n)>Cn^\sigma.
$$

The question is whether there exists a positive exponent whose upper bound fails; §3.3 also recalls that every regular sequence over $\mathbb A$ satisfies some polynomial upper bound. Failure of an upper bound does not assert an eventual lower bound.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness and the unit joint spectral radius threshold for rational matrix pairs](../../../../TheoryOfComputation/undecidable-problems/matrix-and-dynamical-systems/boundedness-of-matrix-products/boundedness-of-all-products-of-two-matrices-is.md)
- [A zero digit matrix relates growth to the joint spectral radius](zero-digit-joint-radius.md)
- [Testing matrix digit products entry by entry](entrywise-matrix-decisions.md)
- [Passing from a power of the base to the base](power-base-descent.md)

## Proof outline

Start with a pair of rational matrices. Use a power $K=k^r\ge 3$ so that digit zero can carry the zero matrix and two nonzero digits can carry the pair, even when $k=2$. Repeat a generator for any remaining digits. By the joint spectral radius criterion, the radius is at most one exactly when the norm of the base-$K$ digit product is $O(n^\varepsilon)$ for every $\varepsilon>0$.

The fixed entries of the product are regular scalar sequences. Test each entry and its negative, converting their rational representations from base $K$ to base $k$ without changing the index $n$. All tests must answer **no** to at least polynomial growth exactly when all entries in absolute value, hence the matrix norm, satisfy every positive-power upper bound. This would decide whether the original pair has joint spectral radius at most one.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §3.3, Theorem F and its proof, Lemma 3.4 and Corollary G; for passage from a power base to the fixed base, see the proof of Theorem B. The opening of §3.3 cites Allouche and Shallit, Theorem 2.10, for the polynomial upper bound.
