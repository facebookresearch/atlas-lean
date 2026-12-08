# A dominance condition for belief-free full implementation under public concavity

In the environment of full implementation under belief restrictions, assume each $\Theta_j$ has more than one point (an agent whose type set is a single point has a fixed report and can be dropped), let $X \subseteq \mathbb{R}$, assume single crossing $\partial^2 v_i/\partial x\,\partial\theta_i > 0$, and let $d$ be strictly increasing in each $\theta_i$. Assume moreover public concavity: for all $i$ and $j$, $\partial^2 v_i/\partial x^2$ and $\partial^2 v_i/\partial x\,\partial\theta_j$ do not depend on $\theta$, and $d$ is linear in $\theta$. Then each $b_{ij} = \partial^2 v_i/\partial x\,\partial\theta_j$ is a constant (independent of $x$ as well as $\theta$), with $b_{ii} > 0$. If, for every $i$,

$$b_{ii} > \sum_{j \neq i} |b_{ij}|,$$

and the canonical direct mechanism satisfies the regularity of rationalizability under the belief-free restrictions: for every $i$, the set $R_i = \bigcap_k R^{i,k}$ of pairs $(\theta_i, m_i)$ that survive $\mathcal{B}^{BF}$-rationalizability is closed in $\Theta_i \times M_i$, and every such $m_i$ lies in $BR_{\theta_i}(\mu)$ for some $\mu \in C^{\mathcal{B}^{BF}}_{\theta_i}$ concentrated on $\prod_{j \neq i} R_j$. Then the canonical direct mechanism $(d, t^*)$ belief-free fully implements $d$. The page assumes that regularity hypothesis.

## Proof sketch

Write $b_{ij}(x)$ for $\partial^2 v_i/\partial x\,\partial\theta_j$, which by public concavity depends on $x$ only and is continuously differentiable because $v_i$ is three times continuously differentiable (a maintained assumption of the source). Here $X$ is a compact interval with more than one point, as $d$ is strictly increasing, and derivatives at endpoints of $X$ and of the $\Theta_j$ are one-sided. Integrating in $\theta$ along a segment gives $\frac{\partial v_i}{\partial x}(x, \theta)$ $- \frac{\partial v_i}{\partial x}(x, m)$ $= \sum_j b_{ij}(x)(\theta_j - m_j)$. The derivative of the left side in $x$ is $\frac{\partial^2 v_i}{\partial x^2}(x, \theta)$ $- \frac{\partial^2 v_i}{\partial x^2}(x, m) = 0$, as $\partial^2 v_i/\partial x^2$ does not depend on $\theta$; so $\sum_j b_{ij}'(x)(\theta_j - m_j) = 0$ for all $\theta$ and $m$, and taking $\theta$ and $m$ that differ only in coordinate $j$ gives $b_{ij}' = 0$. So each $b_{ij}$ is a constant. With $d$ linear, $\delta_i = \partial d/\partial\theta_i$ is a constant, positive as $d$ is strictly increasing. In the canonical mechanism the derivative of $i$'s ex post payoff in his own report is

$$W_i(m; \theta) = \Big(\frac{\partial v_i}{\partial x}(d(m), \theta) - \frac{\partial v_i}{\partial x}(d(m), m)\Big)\frac{\partial d}{\partial\theta_i}(m) = \delta_i \sum_j b_{ij}(\theta_j - m_j),$$

so $\partial^2 U_i/\partial m_i\,\partial m_j = -\delta_i b_{ij}$ for every $j$, at every report profile and state. Hence the expected payoff has second derivative $-\delta_i b_{ii} < 0$ under every conjecture, which is strict concavity; the canonical mechanism is strictly ex post incentive compatible by single crossing and monotonicity, which is strict incentive compatibility for the belief-free restrictions; and since the cross effects are constant, the limited-strategic-externalities condition reads $\delta_i b_{ii} > \delta_i \sum_{j \neq i} |b_{ij}|$, for every conjecture and all reports. The limited-strategic-externalities theorem then gives belief-free full implementation.

## Depends on

- [Full implementation under belief restrictions](full-implementation-under-belief-restrictions.md)

## Proof depends on

- [Single crossing makes the canonical mechanism ex post incentive compatible](single-crossing-makes-the-canonical-mechanism-ex-post-incentive-compatible.md)
- [Limited strategic externalities give full implementation](segment-bounded-strategic-externalities-give-full-implementation.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section I ($v_i$ three times continuously differentiable, $X$ compact and convex), Section III.A (the function $W_i$), Section IV.A (Assumption 1, Proposition 2, Assumption 2 and the discussion of environments with public concavity following it).
