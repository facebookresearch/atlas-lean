# Stoker's completeness aggregation theorem

When household attributes follow a complete exponential family, the mean of individual behavior is a linear function of the means of the sufficient statistics for every parameter value exactly when individual behavior is itself linear in those statistics.

**Setting.** Household attributes $A$ take values in a measurable space with densities $\pi(A\mid\theta)=c(\theta)\,h(A)\exp\bigl(\theta\cdot T(A)\bigr)$, $\theta\in\Theta$, where $\Theta\subseteq\mathbb{R}^L$ contains a nonempty open set, so the family is complete. Individual behavior is a measurable $x(A)\in\mathbb{R}^n$ with $E_\theta\lVert x(A)\rVert<\infty$ for all $\theta$.

**Theorem (Stoker 1984).** There are $a\in\mathbb{R}^n$ and an $n\times L$ matrix $B$ with

$$
E_\theta\bigl[x(A)\bigr]=a+B\,E_\theta\bigl[T(A)\bigr]\qquad\text{for all }\theta\in\Theta
$$

if and only if $E[x(A)\mid T(A)]=a+B\,T(A)$ almost surely; the conditional law of $A$ given $T(A)$ is parameter independent. The aggregate mean function identifies that conditional mean up to null sets. It identifies $x$ itself when $x$ is measurable with respect to $T(A)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Stoker (1984), Completeness, distribution restrictions, and the form of aggregate functions, Econometrica 52](https://doi.org/10.2307/1911190)
