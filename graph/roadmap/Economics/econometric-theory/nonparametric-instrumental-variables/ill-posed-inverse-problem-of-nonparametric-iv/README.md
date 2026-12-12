# Nonparametric instrumental variables as an ill-posed inverse problem

In the model $Y = g(X) + U$ with $E(U \mid W) = 0$ and $(X, W)$ supported on the unit square with a bounded joint density and $g$ square-integrable on $[0, 1]$, the function $z \mapsto E\{E(Y \mid W)\, f_{XW}(z, W)\}$ equals $Tg$ for the integral operator $T$ with kernel $t(x, z) = \int_0^1 f_{XW}(x, w) f_{XW}(z, w)\, dw$, so $g$ is identified when $T$ is injective.

## Idea

An instrument does not reveal $g$ itself: multiplying the conditional mean of $Y$ given $W$ by a function of $W$ and averaging yields averages of $g$ against the joint distribution of $X$ and $W$. Choosing the weight $f_{XW}(z, \cdot)$ turns these averages into an integral equation $Tg = \varphi$ whose right side is determined by the distribution of the observed data. Solving such an equation is unstable when the eigenvalues of $T$ accumulate at zero, because the inverse of $T$ is then unbounded. The source goes on to regularize the inversion and to study rates of convergence; those results are not stated here.

## Statements

- [Identification of nonparametric IV regression through a Fredholm equation of the first kind](identification-through-the-normal-equation-operator.md)
- [Nonparametric instrumental variable regression and its normal-equation operator](nonparametric-iv-model.md): the model and the operator

## Sources

- P. Hall and J. L. Horowitz, "Nonparametric methods for inference in the presence of instrumental variables", *The Annals of Statistics* 33(6):2904–2929, 2005, <https://doi.org/10.1214/009053605000000714>, Sections 1, 2.1 and 4.1.
