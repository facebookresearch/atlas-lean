# From an excess CDF to an exact block tail

Let $X_1,\ldots,X_n$ be IID real observations, $n\ge1$, with CDF $F$. Fix $u$ with crossing probability $p_u=1-F(u)>0$. Write $F_u$ for the conditional excess CDF and $M_n=\max_i X_i$. For every $y\ge0$,

$$
\Pr(M_n>u+y)=1-\bigl[1-p_u\{1-F_u(y)\}\bigr]^n.
$$

## Why the crossing rate matters

Since $y\ge0$, the event $X_1>u+y$ implies $X_1>u$. Thus $\Pr(X_1>u+y)=p_u\Pr(X_1-u>y\mid X_1>u)$. Take the probability of no crossing in $n$ observations and complement it. At $y=0$ the answer is $1-(1-p_u)^n$, even when there is mass exactly at $u$: observations equal to $u$ are not crossings. A negative $y$ would invalidate the event inclusion. Replacing $F_u$ by a fitted model or $p_u$ by a sample fraction is a separate estimation step, not an equality asserted here.

## Depends on

- [Conditional excess CDF](threshold-excesses.md)
- [Independent observations and their finite-dimensional product law](../../../foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Distribution functions](../../../convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

- [Conditional excess CDF](threshold-excesses.md)
- [IID maximum law](iid-maximum.md)

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.2.1, Definition 5.13 (conditional CDF)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=24)
- [Richard A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), slide 4 (IID maximum CDF)](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=2)
