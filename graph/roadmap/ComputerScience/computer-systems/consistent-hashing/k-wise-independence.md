# $k$-wise independence of random variables

Let $k$ be a positive integer and $I$ an index set. A family $(X_i)_{i\in I}$ of real random variables on one probability space is **$k$-wise independent** if for each finite $J\subseteq I$ with $|J|\le k$, the variables $(X_j)_{j\in J}$ are jointly independent. For each nonempty such $J$ this means that for every choice of Borel sets $A_j\subseteq\mathbb R$,

$$
\Pr\left(\bigcap_{j\in J}\{X_j\in A_j\}\right)
=\prod_{j\in J}\Pr(X_j\in A_j).
$$

For $J=\varnothing$ the event is the whole space and the empty product is $1$.

## Depends on

- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Independence of σ-fields, random variables and events](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- Jeanette P. Schmidt, Alan Siegel and Aravind Srinivasan, [*Chernoff-Hoeffding Bounds for Applications with Limited Independence*](https://www.cs.umd.edu/~srin/PDF/ch-bounds.pdf), *SIAM Journal on Discrete Mathematics* 8 (1995), §1, p. 2 of the authors' copy (definition of $k$-wise independence).
