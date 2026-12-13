# Testing a value of the target as linear moment inequalities with linear nuisance parameters

Let $\Delta = \{\delta : A\delta \le d\}$ be a [polyhedral trend restriction](../parallel-trends-violations/polyhedral-trend-restrictions.md) in the [event-study setting](../parallel-trends-violations/event-study-decomposition.md), let $l \in \mathbb{R}^{\bar T}$ be nonzero, and let $L_{\mathrm{post}} = (0, I_{\bar T})^{\top}$. Choose an invertible $\bar T \times \bar T$ matrix $\Gamma$ whose first row is $l^{\top}$, put $\tilde A = A L_{\mathrm{post}} \Gamma^{-1}$, and write $\tilde A_{(\cdot,1)}$ for its first column and $\tilde X = \tilde A_{(\cdot,-1)}$ for the matrix of its other columns.

**Theorem.** For $\beta \in \mathbb{R}^{\underline T + \bar T}$ and $\bar\theta \in \mathbb{R}$, put $\mu = A\beta - d$. The following are equivalent:

1. $\bar\theta \in \mathcal{S}(\beta, \Delta)$, that is, there are $\delta \in \Delta$ and $\tau_{\mathrm{post}} \in \mathbb{R}^{\bar T}$ with $l^{\top}\tau_{\mathrm{post}} = \bar\theta$ and $\beta = \delta + L_{\mathrm{post}}\tau_{\mathrm{post}}$;
2. there is $\tau_{\mathrm{post}} \in \mathbb{R}^{\bar T}$ with $l^{\top}\tau_{\mathrm{post}} = \bar\theta$ and $\mu - A L_{\mathrm{post}}\tau_{\mathrm{post}} \le 0$;
3. there is $\tilde\tau \in \mathbb{R}^{\bar T - 1}$ with $\mu - \tilde A_{(\cdot,1)}\bar\theta - \tilde X\tilde\tau \le 0$.

When $\bar T = 1$, $\tilde\tau$ is absent and condition 3 reads $\mu - \tilde A_{(\cdot,1)}\bar\theta \le 0$. The source states conditions 2 and 3 for the mean $\mu$ of $Y_n = A\hat\beta_n - d$ when $\hat\beta_n$ is normal with mean $\beta$: the null hypothesis that $\theta = \bar\theta$ and $\delta \in \Delta$ is a system of moment inequalities whose nuisance parameter $\tilde\tau$ enters linearly.

**Proof.** Conditions 1 and 2 are equivalent because, given $\tau_{\mathrm{post}}$, the decomposition determines $\delta = \beta - L_{\mathrm{post}}\tau_{\mathrm{post}}$, which lies in $\Delta$ exactly when $A\beta - A L_{\mathrm{post}}\tau_{\mathrm{post}} \le d$. For conditions 2 and 3, note that

$$
A L_{\mathrm{post}}\tau_{\mathrm{post}} = \tilde A \Gamma\tau_{\mathrm{post}}
$$

and that the first entry of $\Gamma\tau_{\mathrm{post}}$ is $l^{\top}\tau_{\mathrm{post}}$. If $\tau_{\mathrm{post}}$ satisfies condition 2, then $\tilde\tau = \Gamma_{(-1,\cdot)}\tau_{\mathrm{post}}$, the vector of the other entries of $\Gamma\tau_{\mathrm{post}}$, gives

$$
A L_{\mathrm{post}}\tau_{\mathrm{post}} = \tilde A_{(\cdot,1)}\bar\theta + \tilde X\tilde\tau
$$

and so satisfies condition 3. Conversely, if $\tilde\tau$ satisfies condition 3, then $\tau_{\mathrm{post}} = \Gamma^{-1}(\bar\theta, \tilde\tau)$ has $l^{\top}\tau_{\mathrm{post}} = \bar\theta$ and

$$
A L_{\mathrm{post}}\tau_{\mathrm{post}} = \tilde A(\bar\theta, \tilde\tau) = \tilde A_{(\cdot,1)}\bar\theta + \tilde X\tilde\tau,
$$

so it satisfies condition 2.

## Depends on

- [Event-study causal decomposition and its identified set](../parallel-trends-violations/event-study-decomposition.md)
- [Polyhedral trend restrictions](../parallel-trends-violations/polyhedral-trend-restrictions.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof above is complete and uses only the definitions and matrix algebra.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 3.1, equations (12) and (13), with footnotes 13 (the change of basis $\Gamma$) and 14 (column notation).
