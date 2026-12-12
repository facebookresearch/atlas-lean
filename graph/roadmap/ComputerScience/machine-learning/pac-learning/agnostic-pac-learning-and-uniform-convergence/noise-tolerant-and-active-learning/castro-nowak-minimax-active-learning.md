# Castro-Nowak minimax rates of active learning under Tsybakov noise

For one-dimensional threshold classification under a margin condition with exponent $\kappa > 1$, adaptive label queries achieve excess risk of order $(\log n/n)^{\kappa/(2\kappa-2)}$, and for nondegenerate margin classes this is optimal up to the logarithm, compared with $n^{-\kappa/(2\kappa-1)}$ for passive sampling.

Let $X = [0,1]$ with the uniform marginal, labels $Y \in \{0,1\}$ with regression function $\eta(x) = P(Y = 1 \mid X = x)$, and fix constants $\kappa > 1$, $0 < c \le C$ and $\delta_0 \in (0, 1/2]$. Let $\mathcal{P}(\kappa)$ be the set of $\eta$ for which there is $\theta \in [0,1]$ with $\eta(x) \ge 1/2$ for $x \ge \theta$ and $\eta(x) < 1/2$ for $x < \theta$, such that

$$
|\eta(x) - 1/2| \ge c\,|x - \theta|^{\kappa - 1} \ \text{ whenever } |\eta(x) - 1/2| \le \delta_0, \qquad |\eta(x) - 1/2| \le C\,|x - \theta|^{\kappa - 1} \ \text{ for all } x .
$$

An active learner chooses each query point $X_i \in [0,1]$ as a function of previous queries and labels and observes an independent label $Y_i \sim \operatorname{Bernoulli}(\eta(X_i))$; a passive learner observes $n$ i.i.d. uniform points with labels. Risk is the excess classification risk of the output set $[\hat\theta, 1]$ under the uniform marginal.

**Theorem (Castro-Nowak).** (i) For all constants $\kappa > 1$, $0 < c \le C$ and $\delta_0$, there is an active learner whose expected excess risk over $\mathcal{P}(\kappa)$ after $n \ge 2$ queries is at most a constant times $(\log n/n)^{\kappa/(2\kappa-2)}$; this uses only the lower margin condition. (ii) For each $\kappa > 1$ there are constants $c_0 < C_0$ and $\delta_1 > 0$ such that whenever $c \le c_0$, $C \ge C_0$ and $\delta_0 \le \delta_1$ (so that $\mathcal{P}(\kappa)$ contains the source's nondegenerate lower-bound families), the minimax expected excess risk after $n$ active queries is at least a constant times $n^{-\kappa/(2\kappa-2)}$, and the passive minimax rate over $\mathcal{P}(\kappa)$ is of order $n^{-\kappa/(2\kappa-1)}$.

## Expansion

Lower bounds use a reduction to estimating the location of a change point with active queries and Fano/Assouad arguments over hypercubes of boundary perturbations whose magnitude is matched to the noise exponent. Upper bounds use probabilistic bisection in one dimension and, in higher dimensions, a dyadic partition of the first $d-1$ coordinates with one-dimensional active change-point estimation in each cell and polynomial interpolation of the boundary. A good expansion adds pages for the boundary fragment model, Tsybakov noise near the boundary, and the one-dimensional active change-point lemma.

## Depends on

- [Learners and agnostic PAC learnability](../learners-and-agnostic-pac-learnability.md)
- [Bernstein class condition for fast excess-risk rates](../../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/localized-rademacher-and-fast-rates/bernstein-class-condition.md)

## Proof depends on

- [Fano minimax lower bound for estimation over a separated packing](../../../../../Probability/statistical-estimation/minimax-lower-bounds/fano-and-two-point-minimax-rates/fano-minimax-risk-lower-bound.md)
- [Assouad's lemma for one deterministic estimator](../../../../../Probability/statistical-estimation/minimax-lower-bounds/mul-one-sub-le-four-mul-i-sup.md)

## Sources

- Rui M. Castro, Robert D. Nowak, *Minimax bounds for active learning*, IEEE Transactions on Information Theory 54(5) (2008), Theorems 1-4 (one-dimensional and boundary-fragment active minimax rates). <https://doi.org/10.1109/tit.2008.920189>
