# Impossibility of finite-sample distribution-free conditional coverage

No distribution-free prediction procedure can guarantee finite-sample covariate-conditional coverage $\Pr(Y \in C_n(X) \mid X = x) \ge 1 - \alpha$ across all distributions with nonatomic covariate marginal without outputting prediction sets of infinite expected Lebesgue measure.

Let $d \ge 1$, $n \ge 1$, and $\alpha \in (0, 1)$, and let $\mathcal{P}$ be the class of all probability distributions $P$ on $\mathbb{R}^d \times \mathbb{R}$ whose marginal $P_X$ is nonatomic (in particular, all distributions with a continuous density on $\mathbb{R}^d \times \mathbb{R}$). Suppose $C_n : (\mathbb{R}^d \times \mathbb{R})^n \times \mathbb{R}^d \to \mathcal{B}(\mathbb{R})$ is a measurable prediction-set procedure that achieves **distribution-free finite-sample conditional coverage** at level $1 - \alpha$: for every $P \in \mathcal{P}$ and $P_X$-almost every $x \in \mathbb{R}^d$,

$$
\Pr_{(X_1, Y_1), \dots, (X_n, Y_n), (X, Y) \stackrel{\mathrm{i.i.d.}}{\sim} P}\bigl(Y \in C_n(X) \mid X = x\bigr) \ge 1 - \alpha.
$$

Then for every $P \in \mathcal{P}$ and $P_X$-almost every non-atomic point $x_0 \in \mathbb{R}^d$, the expected Lebesgue measure of $C_n(x_0)$ is infinite: $\mathbb{E}_{P^n}[\operatorname{Leb}(C_n(x_0))] = +\infty$ (indeed, more strongly, for $P_X$-almost every non-atom $x_0$ and Lebesgue-almost every $y \in \mathbb{R}$, $\Pr(y \in C_n(x_0)) \ge 1 - \alpha$).

Thus distribution-free finite-sample validity in conformal prediction is fundamentally a marginal (or group-conditional / localized) property rather than an exact pointwise conditional one.

## Depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Proof depends on

- [Split conformal coverage](../../../../Probability/hypothesis-testing/split-conformal-prediction/of-real-one-sub-le-measure-coe-le-split.md)

## Sources

- J. Lei and L. Wasserman, *Distribution-free prediction bands for non-parametric regression*, Journal of the Royal Statistical Society: Series B 76(1) (2014), 71–96, Lemma 1. <https://doi.org/10.1111/rssb.12021>
- R. F. Barber, E. J. Candès, A. Ramdas, and R. J. Tibshirani, *The limits of distribution-free conditional predictive inference*, Information and Inference: A Journal of the IMA 10(2) (2021), 455–482, Theorem 1. <https://doi.org/10.1093/imaiai/iaaa017>
