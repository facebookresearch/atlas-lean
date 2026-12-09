# The high type's optimal deviation plans can change with the discount factor

In the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md), with $\alpha_\theta$ as in [the optimal penalty contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md), suppose the parameters $\beta_0, c, \lambda_L, \lambda_H$ satisfy

1. $\bar\beta^L_3 \lambda_L > c > \bar\beta^L_4 \lambda_L$, so that $\bar t_L = 3$;
2. $$\bar\beta^L_3 \lambda_L < \bar\beta^H_2 \lambda_H < \bar\beta^L_2 \lambda_L;$$

3. $1 - \lambda_H < (1 - \lambda_L)^2$;
4. the number $\delta^*$ defined by

    $$
    1/(\beta_0 \lambda_L) - 1/(\beta_0 \lambda_H) = \delta^* (1 - \lambda_L) \big( 1/(\bar\beta^H_2 \lambda_H) - 1/(\bar\beta^L_2 \lambda_L) \big)
    $$

    lies in $(0, 1)$.

For each discount factor $\delta \in (0, 1]$, suppose $\mu_0$ is small enough, given $\delta$, that the low type's second-best stopping time at $\delta$ equals $\bar t_L = 3$. Then there is an optimal penalty contract $C^L(\delta) = (3, W^L_0(\delta), \mathbf l^L(\delta))$ for the low type, with $W^L_0(\delta)$ making his participation constraint bind, such that

- $\alpha_H(C^L(\delta)) = \{(1,1,0), (1,0,1)\}$ for $\delta \in (0, \delta^*)$;
- $\alpha_H(C^L(\delta)) = \{(1,1,0), (1,0,1), (0,1,1)\}$ for $\delta = \delta^*$;
- $\alpha_H(C^L(\delta)) = \{(1,0,1), (0,1,1)\}$ for $\delta \in (\delta^*, 1)$;
- $\alpha_H(C^L(\delta)) = \{(1,1,0), (1,0,1), (0,1,1)\}$ for $\delta = 1$.

In particular, under these contracts, the non-consecutive plan $(1,0,1)$ is optimal for the high type at every $\delta$, and the stopping plan $(1,1,0)$ is optimal at $\delta = 1$ but not for $\delta \in (\delta^*, 1)$.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Proof depends on

None.

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 6, Example 1, with its sufficient conditions in footnote 40, the binding participation constraint in footnote 41, and the numerical illustration in Figure 4 ($\beta_0 = 0.86$, $c = 0.1$, $\lambda_L = 0.75$, $\lambda_H = 0.95$). This page states the example under the four conditions of footnote 40, for some optimal penalty contract of length $3$ for the low type, which the source's statement about the optimal penalty contract implies. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
