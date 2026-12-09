# Optimal experimentation contracts when the high type's efficient experimentation is longer

In the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md), with payoffs and contract classes as in [the equivalence of penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md), write $\alpha_\theta(C)$ for the set of action plans maximizing $U^\theta_0(C, \cdot)$, and $\mathbf 1$ for the plan that works in every period of the contract. Suppose the first-best stopping times satisfy $\bar t_H > \bar t_L$.

Then there is an optimal menu $(C^H, C^L)$ in which the principal separates the two types with penalty contracts: a onetime-penalty contract $C^H = (\bar t_H, W^H_0, l^H_{\bar t_H})$ with $l^H_{\bar t_H} < 0 < W^H_0$, and a penalty contract $C^L = (t_L, W^L_0, \mathbf l^L)$ for some $t_L \in \{0, \dots, \bar t_L\}$, such that

1. $l^L_t = -(1 - \delta)\, c / (\bar\beta^L_t \lambda_L)$ for $1 \le t < t_L$, and $l^L_{t_L} = -c / (\bar\beta^L_{t_L} \lambda_L)$ if $t_L \ge 1$;
2. $W^L_0$ makes the low type's participation constraint bind, and $W^L_0 > 0$ when $t_L \ge 1$;
3. if $t_L \ge 1$, the high type gets an information rent: $U^H_0(C^H, \mathbf a) > 0$ for $\mathbf a \in \alpha_H(C^H)$;
4. $\mathbf 1 \in \alpha_H(C^H)$, $\mathbf 1 \in \alpha_L(C^L)$, and $\alpha_H(C^L) = \{\mathbf 1\}$.

## Proof sketch

By [the equivalence of penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md) it suffices to consider penalty contracts. As in the proof of the second-best efficiency result on [the contracting page](first-best-when-effort-or-ability-is-observable.md), one may assume that the low type works in every period of his contract, the high type's participation constraint and the low type's self-selection constraint can be dropped (the latter by giving the high type a severe enough onetime penalty), and the low type's participation constraint and the high type's self-selection constraint bind. Relax the high type's self-selection constraint by assuming that he works in every period if he takes the low type's contract. The objective becomes the expected surplus minus $\mu_0$ times the high type's information rent, and the low type's contract can be optimized separately.

An optimal low-type contract can be taken to have no gaps between working periods. Among such contracts of length $T$, the penalties in item 1 (with $T$ in place of $t_L$) are the unique ones that make the low type indifferent between working and shirking in every period, and with them working is optimal after every history. Any other penalty sequence that induces work can be changed, while keeping work optimal, so as to lower the high type's rent: shifting penalty weight from an early period with a penalty above the critical one to a later period with slack incentives lowers the rent, because the high type is less likely than the low type to reach later periods without success. Hence the optimal low-type contract uses these penalties, and its length $t_L$ maximizes the resulting objective over $\{0, \dots, \bar t_L\}$; the high type works until $\bar t_H$.

It remains to check the relaxed constraint. The ratio $\bar\beta^H_t \lambda_H / (\bar\beta^L_t \lambda_L)$ is strictly decreasing in $t$, and at $t = \bar t_L + 1 \le \bar t_H$ it exceeds $1$, because $\bar\beta^H_t \lambda_H \ge c > \bar\beta^L_t \lambda_L$ there. So $\bar\beta^H_t \lambda_H > \bar\beta^L_t \lambda_L$ for all $t \le \bar t_L$. Since the high type's belief after any history is at least $\bar\beta^H_t$ and the penalties are negative, a backward induction from the last period shows that under $C^L$ the high type strictly prefers to work in every period after every history, so $\alpha_H(C^L) = \{\mathbf 1\}$. The binding constraints give items 2 and 3; for $t_L \ge 1$ the high type's rent is positive because $l^L_t \le 0$, $l^L_{t_L} < 0$ and $(1 - \lambda_H)^k < (1 - \lambda_L)^k$ for $k \ge 1$.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Proof depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)
- [Every experimentation contract has equivalent penalty and bonus forms](experimentation-contracts-have-equivalent-penalty-and-bonus-forms.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 5.1, Theorem 3 and Remark 1, with the proof in Appendix B. This page states the sign of $W^L_0$ and the high type's rent for $t_L \ge 1$. Notation: this page writes $\bar t_\theta$ for the first-best stopping time of type $\theta$ and $t_\theta$ for a second-best stopping time; the source writes these as $t^\theta$ and $\bar t^\theta$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
