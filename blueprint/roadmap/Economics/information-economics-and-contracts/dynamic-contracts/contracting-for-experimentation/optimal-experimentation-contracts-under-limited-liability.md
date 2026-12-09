# Optimal experimentation contracts under limited liability

In the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md), with action plans, payoffs and contract classes as in [the equivalence of penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md) and $\alpha_\theta$ and $\mathbf 1$ as in [the optimal penalty contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md), suppose $\bar t_H > \bar t_L$, $\delta = 1$, and that every transfer $W_0$, $b_t$ and $l_t$ of every contract must be nonnegative.

Then in any optimal menu each type $\theta$ is induced to work, as long as success has not occurred, for some number of periods $t_\theta$, with $t_L \le t_H$, $t_H \le \bar t_H$ and $t_L \le \bar t_L$. The principal can implement the second best with a bonus contract $C^H = (t_H, W^H_0, \mathbf b^H)$ for the high type and a constant-bonus contract $C^L = (t_L, W^L_0, b^L)$ for the low type such that

1. if $t_L \ge 1$, then $b^L = c / (\bar\beta^L_{t_L} \lambda_L)$; if $t_L \ge 2$, the low type gets a rent: $U^L_0(C^L, \mathbf a) > 0$ for $\mathbf a \in \alpha_L(C^L)$;
2. if $t_L \ge 1$, the high type gets a rent: $U^H_0(C^H, \mathbf a) > 0$ for $\mathbf a \in \alpha_H(C^H)$;
3. $\mathbf 1 \in \alpha_H(C^H)$, $\mathbf 1 \in \alpha_L(C^L)$ and $\alpha_H(C^L) = \{\mathbf 1\}$.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)
- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Proof depends on

- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 7.2 and Theorem 8, with its proof in the Supplementary Appendix (Section D.5, from p. SA-7), where the nonnegativity constraints are stated for contracts with lockouts. This page states the low type's rent for $t_L \ge 2$ and the high type's rent for $t_L \ge 1$. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta_{\ell\ell}$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
