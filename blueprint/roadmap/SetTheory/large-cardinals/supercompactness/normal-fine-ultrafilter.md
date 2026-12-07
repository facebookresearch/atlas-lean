# Normal fine ultrafilter on $P_\kappa(\lambda)$

Let $\kappa,\lambda$ be cardinals in a fixed universe, and let $U$ be an ultrafilter on [the subsets of $\lambda$ of size less than $\kappa$](../../infinitary-combinatorics/clubs-stationary-sets-and-normal-ideals/subsets-of-lambda-of-size-less-than-kapp.md), denoted $P_\kappa(\lambda)$. Then $U$ is *normal fine* if it is [fine in Schlicht's convention](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/SetTheory/Cardinal/LargeCardinal/NormalFineUltrafilter.lean#L45) and satisfies the following condition: for every $X\in U$ and every function $f\colon X\to\lambda$ with $f(x)\in x$ for every $x\in X$, there is an $i<\lambda$ such that $\{x\in X:f(x)=i\}\in U$. The fineness condition includes $\kappa\leq\lambda$ and $\kappa$-completeness.

For the criterion using diagonal intersections, see [Diagonal intersections characterize normality](is-normal-fine-ultrafilter-iff-diagonal.md).

## Sources

- P. Schlicht, [*Lecture notes: Advanced topics in mathematical logic*](https://www.math.uni-bonn.de/ag/logik/teaching/2016SS/Advanced%20topics/2016%20Lecture%20notes%20on%20forcing.pdf), May 4, 2016, §1.1, Definitions 1.1.1(a) and 1.1.2(d) (fineness and completeness) and Definition 1.1.5 (normality), pp. 1–2, specialized to ultrafilters.
