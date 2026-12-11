# Scaled Error

For a design $D$ (a map from outcomes to $\mathbb{R}^p$), a response $Y$, a parameter
$\theta \in \mathbb{R}^p$, a penalty sequence $\mathrm{lam}$, a sample size $n$ and a sample
$\mathrm{sample}$ of $n$ outcomes, the scaled error is $\sqrt{n}\,(\hat{\theta} - \theta)$, where
$\hat{\theta} = \operatorname{ridgeEstimate}(D_n, Y \circ \mathrm{sample}, 2\,\mathrm{lam}(n))$
is the normal-equation estimate for the criterion
$(1/2) \sum_i (Y(\mathrm{sample}(i)) - (D_n \theta')_i)^2 + \mathrm{lam}(n) \sum_k (\theta'_k)^2$
(zero when the normal equations are singular), for the design $D_n$ with rows
$D(\mathrm{sample}(i))$.
