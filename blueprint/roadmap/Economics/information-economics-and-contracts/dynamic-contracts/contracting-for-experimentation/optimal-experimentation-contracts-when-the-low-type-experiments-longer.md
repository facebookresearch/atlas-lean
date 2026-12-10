# Optimal experimentation contracts without discounting when the low type's efficient experimentation is at least as long

In the setting of [the optimal penalty contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md), with $\alpha_\theta$ and $\mathbf 1$ as defined there, suppose instead that $\delta = 1$ and $\bar t_H \le \bar t_L$. Then there is an optimal menu in which the principal separates the two types with onetime-penalty contracts, $C^H = (\bar t_H, W^H_0, l^H_{\bar t_H})$ with $l^H_{\bar t_H} < 0 < W^H_0$ and $C^L = (t_L, W^L_0, l^L_{t_L})$ for some $t_L \in \{0, \dots, \bar t_L\}$, such that

1. if $t_L \ge 1$, then

    $$
    l^L_{t_L} = \min\{-c / (\bar\beta^L_{t_L} \lambda_L),\ -c / (\bar\beta^H_{t_{HL}} \lambda_H)\},
    $$

    where $t_{HL} = \max_{\mathbf a \in \alpha_H(C^L)} \#\{n : a_n = 1\}$ is the largest number of periods in which the high type works under an optimal plan for $C^L$;

2. $W^L_0$ makes the low type's participation constraint bind, and $W^L_0 > 0$ when $t_L \ge 1$;
3. if $t_L \ge 1$, the high type gets an information rent: $U^H_0(C^H, \mathbf a) > 0$ for $\mathbf a \in \alpha_H(C^H)$;
4. $\mathbf 1 \in \alpha_H(C^H)$ and $\mathbf 1 \in \alpha_L(C^L)$.

## Depends on

- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Proof depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 6, Theorem 5, with the proof in Appendix C. This page states the sign of $W^L_0$, the high type's rent and the formula for $l^L_{t_L}$ for $t_L \ge 1$. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
