# Even runs and the sign of a product over a finite set

Let $F$ be a finite set of positive integers. A *maximal run* of $F$ is a nonempty set $\{r,r+1,\ldots,s\}$ of consecutive integers contained in $F$ such that neither $r-1$ nor $s+1$ belongs to $F$. Then the following are equivalent:

1. $\prod_{f\in F}(y-f)\ge0$ for every integer $y\ge0$;
2. every maximal run of $F$ has an even number of elements.

For $F=\varnothing$ the product is $1$ and $F$ has no runs, so both conditions hold.

Consequently, for real $a>0$, all the numbers $\bigl(\prod_{f\in F}(y-f)\bigr)\frac{a^y}{y!}$ with an integer $y\ge0$ are nonnegative exactly when every maximal run of $F$ has an even number of elements.

## Depends on

None.

## Proof depends on

- Factorials of natural numbers are positive (`Nat.factorial_pos` in Mathlib), so $a^y/y!>0$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Antonio J. Durán, [*Exceptional Charlier and Hermite orthogonal polynomials*](https://doi.org/10.1016/j.jat.2014.03.004), *Journal of Approximation Theory* **182** (2014), 29–58, Definition 4.2, for the condition on the runs; locators in the author’s arXiv:1309.1175v3, p. 23.
- The statement in this form and its proof are derived here.
