# Identified set under a polyhedral restriction as the values of a linear program

**Theorem.** Let $\Delta = \{\delta : A\delta \le d\}$ be a [polyhedral trend restriction](polyhedral-trend-restrictions.md), let $\beta \in \mathbb{R}^{\underline T + \bar T}$, and let $l \in \mathbb{R}^{\bar T}$ define the target $\theta = l^{\top}\tau_{\mathrm{post}}$. Then the [identified set](event-study-decomposition.md) is

$$
\mathcal{S}(\beta, \Delta) = \bigl\{\, l^{\top}\tau_{\mathrm{post}} : \tau_{\mathrm{post}} \in \mathbb{R}^{\bar T},\ -A_{(\cdot,\mathrm{post})}\tau_{\mathrm{post}} \le d - A\beta \,\bigr\}.
$$

In particular its supremum is the value of the linear program

$$
\theta^{ub}(\beta, \Delta) = \sup_{\tau_{\mathrm{post}}} l^{\top}\tau_{\mathrm{post}} \quad \text{subject to} \quad -A_{(\cdot,\mathrm{post})}\tau_{\mathrm{post}} \le d - A\beta, \qquad (16)
$$

and its infimum is the value of the same program with the supremum replaced by an infimum.

**Proof.** Let $L_{\mathrm{post}} = (0, I_{\bar T})^{\top}$, so that $(0, \tau_{\mathrm{post}}) = L_{\mathrm{post}}\tau_{\mathrm{post}}$ and $A L_{\mathrm{post}} = A_{(\cdot,\mathrm{post})}$. A value $\theta$ lies in $\mathcal{S}(\beta, \Delta)$ exactly when there are $\delta \in \Delta$ and $\tau_{\mathrm{post}}$ with $l^{\top}\tau_{\mathrm{post}} = \theta$ and $\beta = \delta + L_{\mathrm{post}}\tau_{\mathrm{post}}$. Given $\tau_{\mathrm{post}}$, the second condition determines $\delta = \beta - L_{\mathrm{post}}\tau_{\mathrm{post}}$, and this $\delta$ lies in $\Delta$ exactly when $A\beta - A_{(\cdot,\mathrm{post})}\tau_{\mathrm{post}} \le d$, that is, when $-A_{(\cdot,\mathrm{post})}\tau_{\mathrm{post}} \le d - A\beta$.

## Depends on

- [Event-study causal decomposition and its identified set](event-study-decomposition.md)
- [Polyhedral trend restrictions](polyhedral-trend-restrictions.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete and uses only the definitions.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 3.5.1, equation (16) and the sentence before it. The source writes the program with a maximum; the page writes a supremum, which is a maximum whenever the program is feasible and bounded.
