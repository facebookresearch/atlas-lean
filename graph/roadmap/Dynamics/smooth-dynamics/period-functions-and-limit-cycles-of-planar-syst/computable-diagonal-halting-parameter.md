# A computable real parameter for diagonal halting

Fix an enumeration $(M_k)_{k\ge 1}$ of single-tape Turing machines in which every machine occurs and its description can be computed from its index. Use a fixed effective encoding of positive integers as inputs. For positive integers $k$ and $i$, let $g(k,i)$ be $1$ if $M_k$ halts on input $k$ in at most $i$ steps, and $0$ otherwise. Set

$$
G(k)=\sum_{i=1}^{\infty}2^{-i-1}g(k,i).
$$

The values of $G$ lie in $[0,1/2]$, and $G(k)>0$ exactly when $M_k$ halts on input $k$. One algorithm, given any positive integers $k$ and $n$, returns a rational approximation to $G(k)$ with absolute error at most $2^{-n}$.

## Depends on

- [Halting of a single-tape machine](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Bounded halting of a single-tape machine](../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/halts-within.md)

## Proof depends on

- [Halting is halting within some number of steps](../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/dom-eval-iff-exists-halts-within.md)

## Sources

- D. S. Graça and N. Zhong, "Computing the exact number of periodic orbits for planar flows", Transactions of the American Mathematical Society 375 (2022), 5491–5538, doi:10.1090/tran/8644; arXiv:2101.07701v2, Section 4, proof of Theorem A, p. 10.
