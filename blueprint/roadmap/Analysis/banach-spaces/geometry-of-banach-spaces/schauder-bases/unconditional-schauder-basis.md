# Unconditional Schauder bases

Let $K$ be a nontrivially normed field, $X$ a normed $K$-space, and $\beta$ an arbitrary index type. An unconditional Schauder basis of $X$ indexed by $\beta$ consists of vectors $e_i\in X$ and continuous $K$-linear functionals $f_i:X\to K$, indexed by $i\in\beta$, with $f_i(e_j)=\delta_{ij}$. For every $x\in X$, the sums $\sum_{i\in A} f_i(x)\,e_i$ converge in norm to $x$ along the net of finite subsets $A\subseteq\beta$, directed by inclusion.

## Sources

- The mathlib Community, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`UnconditionalSchauderBasis` and the `GeneralSchauderBasis` fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/Bases.lean#L104-L138); [summation filter for the net over finite subsets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/SummationFilter.lean#L168-L171).
