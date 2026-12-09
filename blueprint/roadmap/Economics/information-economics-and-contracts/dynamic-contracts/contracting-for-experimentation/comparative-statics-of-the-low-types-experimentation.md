# Comparative statics of the low type's second-best experimentation

In the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md), suppose $\bar t_H > \bar t_L$. For $T \in \{0, 1, \dots, \bar t_L\}$ let $l_t(T)$, $t = 1, \dots, T$, be the low type's penalties in [the optimal penalty contracts for that case](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md) with termination date $T$ in place of $t_L$, and let

$$
V(T) = (1 - \mu_0) \Big[ \beta_0 \sum_{t=1}^T \delta^t (1 - \lambda_L)^{t-1} (\lambda_L - c) - (1 - \beta_0) \sum_{t=1}^T \delta^t c \Big] - \mu_0 \beta_0 \sum_{t=1}^T \delta^t \Big[ l_t(T) \big((1 - \lambda_H)^t - (1 - \lambda_L)^t\big) - c \big((1 - \lambda_H)^{t-1} - (1 - \lambda_L)^{t-1}\big) \Big],
$$

the low type's expected surplus weighted by $1 - \mu_0$, minus the high type's information rent from the low type's contract weighted by $\mu_0$. Let $t_L$ be the largest maximizer of $V$ on $\{0, \dots, \bar t_L\}$, the low type's second-best stopping time.

Consider changes in one parameter at a time, among $\beta_0, \mu_0, c, \lambda_L, \lambda_H$, that keep $\bar t_H > \bar t_L$. Then $t_L$ is weakly increasing in $\beta_0$ and in $\lambda_L$, weakly decreasing in $c$ and in $\mu_0$, and not monotone in $\lambda_H$. The distortion $\bar t_L - t_L$ is weakly increasing in $\mu_0$, and is not monotone in any of $\beta_0$, $\lambda_L$, $\lambda_H$ and $c$.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Proof depends on

- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 5.1, Proposition 2 and Remark 1; the objective $V$ is (B.20) in Appendix B, and the proof, which selects the largest maximizer, is in the Supplementary Appendix (pp. SA-2–SA-3). Here "not monotone" means that some change in the parameter raises the quantity and another lowers it, as the source's "can increase or decrease". Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
