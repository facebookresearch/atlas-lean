# Entropic dual representation of the indifference value

For the [exponential utility indifference value process](exponential-utility-indifference-value-process.md):

1. $Z^E_T = c_E\exp(G_T(\vartheta^E))$ for a constant $c_E \in (0, \infty)$ and some $\vartheta^E \in \Theta$;
2. for every $t \in [0, T]$, almost surely,

    $$C_t(B; \alpha) = \operatorname*{ess\,sup}_{Q \in \mathcal P^{e,f}} E_Q\Big[B - \frac1\alpha\log Z^Q_{t,T} \,\Big|\, \mathcal F_t\Big] - \operatorname*{ess\,sup}_{Q \in \mathcal P^{e,f}} E_Q\Big[-\frac1\alpha\log Z^Q_{t,T} \,\Big|\, \mathcal F_t\Big],$$

    and the second supremum is attained at $Q = Q^E$.

## Depends on

- [Exponential utility indifference value process](exponential-utility-indifference-value-process.md)

## Proof route

The exponential form of the minimal entropy density and the membership $\vartheta^E \in \Theta$ come from the known structure of the minimal entropy martingale measure. The dynamic version of the duality between exponential utility maximization and relative entropy minimization, applied under $P$ and under the measure with density proportional to $e^{\alpha B}$, gives $V^B_t(0) = -\exp(-\alpha\tilde V^B_t)$ with

$$\tilde V^B_t = \operatorname{ess\,inf}_Q E_Q[\frac1\alpha\log Z^Q_{t,T} - B \mid \mathcal F_t]$$

and the representation follows from the definition of $C_t$.

## Sources

- M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation", *The Annals of Applied Probability* 15(3):2113–2143, 2005, <https://doi.org/10.1214/105051605000000395>, read from the IMS electronic reprint arXiv:math/0508489v1, which differs from the original only in pagination and typographic detail: Section 1, Propositions 1 and 2 with their proofs.
