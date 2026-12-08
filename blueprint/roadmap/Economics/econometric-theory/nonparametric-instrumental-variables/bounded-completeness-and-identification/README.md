# Bounded completeness and identification of nonparametric IV regression

If the structural function in $E\{Y_1 - g(Y_2) \mid X\} = 0$ is known to be bounded and a bounded solution exists, it is determined up to a null event for the law of $Y_2$ exactly when the conditional distribution of $Y_2$ given $X$ is boundedly complete: every bounded function of $Y_2$ whose conditional mean given $X$ vanishes is zero almost surely.

## Idea

Two solutions of the moment condition differ by a function of the endogenous regressor whose conditional mean given the instrument is zero, so identification is exactly the absence of nonzero such functions in the class where the structural function lies. Restricting that class to bounded functions, as budget shares between $0$ and $1$ do for Engel curves, replaces completeness, which holds for few families beyond exponential families, by the much weaker bounded completeness. The source uses this to identify a shape-invariant system of Engel curves in which demographic composition shifts log total expenditure inside each curve.

## Statements

- [Bounded completeness is equivalent to identification of a bounded structural function](bounded-completeness-identifies-bounded-structural-functions.md)
- [Completeness and bounded completeness of a conditional distribution](bounded-completeness.md): the definitions

## Sources

- R. Blundell, X. Chen and D. Kristensen, "Semi-nonparametric IV estimation of shape-invariant Engel curves", *Econometrica* 75(6):1613–1669, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00808.x>, Section 2 and Appendix A.
