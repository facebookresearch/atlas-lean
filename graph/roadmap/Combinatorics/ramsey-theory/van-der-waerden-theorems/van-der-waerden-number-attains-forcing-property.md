# The positive van der Waerden number attains the forcing property

For any natural $r>0$ and $k>0$, the [van der Waerden forcing number](van-der-waerden-forcing-number.md) $W(r,k)$ is positive. At $N=W(r,k)$, every $c:\mathbb N\to[r]$ has a monochromatic $k$-term arithmetic progression with positive common difference satisfying $a+(k-1)d<N$. This is the realization of the infimum, not a forcing statement when the set of positive forcing sizes is empty.

## Depends on

- [Van der Waerden forcing number](van-der-waerden-forcing-number.md).

## Proof depends on

- [Van der Waerden's theorem](van-der-waerden.md), shifting a coloring of $\{1,\ldots,N\}$ to the interval $[0,N)$ and taking the least positive forcing size.

## Sources

- M. R. Dransfield, L. Liu, V. W. Marek and M. Truszczyński, *Satisfiability and computing van der Waerden numbers*, Electron. J. Combin. 11 (2004), #R41, [paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r41/pdf/), Section 2, p. 3: their Theorem 2.1 (van der Waerden's theorem) gives, for positive $k$ and $l$, a positive integer $m$ such that every partition of $\{1,\dots,m\}$ into $k$ blocks has a block containing an arithmetic progression of length at least $l$, and $W(k,l)$ is defined as the least such $m$.
- Formal statement: OpenAI's formal development (openai/math at 3344da59), [Finiteness and attainment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/UpperBound.lean#L276-L287) and [Natural infimum attainment](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/ProgressionColoring/Basic.lean#L141-L148).
