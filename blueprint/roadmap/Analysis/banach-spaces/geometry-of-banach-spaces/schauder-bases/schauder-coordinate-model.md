# The continuous-coordinate Schauder model

Let $K$ be a nontrivially normed field and $X$ a normed $K$-space. A Schauder basis of $X$ consists of vectors $e_n\in X$ and continuous $K$-linear functionals $f_n:X\to K$, indexed by $n\in\mathbb N$, with $f_n(e_m)=\delta_{nm}$. For every $x\in X$, the partial sums $\sum_{n\lt N} f_n(x)\,e_n$ converge in norm to $x$ as $N\to\infty$.

## Sources

- The mathlib Community, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`SchauderBasis` and the `GeneralSchauderBasis` fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean#L104-L122); [summation filter for ordered partial sums](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/SummationFilter.lean#L245-L248).
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction, printed p81.
