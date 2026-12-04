# When affine prediction agrees with the conditional mean

Let $X$ and $Y$ be square-integrable real random variables on a probability
space with $\operatorname{Var}(X)>0$. Write $m=\mathbb E[Y\mid\sigma(X)]$ and let
$\widehat Y=a+bX$ minimize $\mathbb E[(Y-a-bX)^2]$ over real $a,b$.
Then $\widehat Y=m$ almost surely if and only if $m$ is almost surely an affine
function of $X$.

For example, take $X$ uniform on $\{-1,0,1\}$ and $Y=X^2$. The conditional
mean is $m=X^2$, since $Y$ is a function of $X$. But $\mathbb E[X]=0$ and
$\mathbb E[X^3]=0$, so $\operatorname{Cov}(Y,X)=0$ and the best affine predictor
is the constant $\mathbb E[Y]=2/3$. No affine function has values $1,0,1$ at
$-1,0,1$, respectively.

## Depends on

- [Conditional expectation given a sub-$\sigma$-algebra](conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional expectation as an orthogonal projection in $L^2$](conditional-expectation-in-l2.md)
- [Population least-squares slope and intercept](../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)

## Proof

The population least-squares formula gives the unique minimizing pair
$b=\operatorname{Cov}(Y,X)/\operatorname{Var}(X)$ and
$a=\mathbb E[Y]-b\mathbb E[X]$. Every candidate $g=a'+b'X$ is square-integrable
and $\sigma(X)$-measurable, so $m-g$ lies in the subspace onto which $Y$ projects.
By orthogonality, the cross term of $(Y-m)+(m-g)$ has expectation zero. Hence

$$
\mathbb E[(Y-g)^2]=\mathbb E[(Y-m)^2]+\mathbb E[(m-g)^2].
$$

This is the [Pythagorean identity for the conditional mean](../conditional-expectation-as-the-best-predictor/integral-sq-sub-eq-integral-sq-sub-cond.md) restricted to affine predictors. If $m$ has an affine version, that candidate attains the first term alone; therefore the minimizing $\widehat Y$ must also have $\mathbb E[(m-\widehat Y)^2]=0$, which gives almost-sure equality. Conversely, equality to $\widehat Y$ gives an affine version of $m$.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 4.1.15 and its proof, p. 213 in the [author's January 2019 PDF](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf). The criterion and example apply the projection argument to affine predictors.
