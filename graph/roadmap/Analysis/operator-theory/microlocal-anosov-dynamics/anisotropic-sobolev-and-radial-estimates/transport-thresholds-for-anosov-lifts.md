# Transport thresholds for Anosov lifts

Let $X$ generate a smooth Anosov flow $\varphi_t$ on a nonempty closed Riemannian manifold $M$ with a smooth positive density. Let $\mathbf X$ be a [lift](semiclassical-absorption-for-anosov-lifts.md) to a smooth Hermitian bundle $\mathcal E$ of finite positive rank. Write $T_t(x):\mathcal E_x\to\mathcal E_{\varphi_t(x)}$ for transport, so $(e^{-t\mathbf X}u)(\varphi_t(x))=T_t(x)u(x)$ for smooth sections $u$. Let $J_t(x)$ be the absolute Jacobian of $\varphi_t$ for the given density.

For real $m_u\le 0\le m_s$, let $r_u(m_u)$ and $r_s(m_s)$ be the least real exponents in the respective inequalities below. Each inequality must hold for every $\epsilon>0$ with some $C_\epsilon>0$ independent of $x\in M$ and $t\ge 0$:

$$
\begin{aligned}
J_t(x)^{1/2}\|T_t(x)\|\,\|d\varphi_t(x)|_{E_s(x)}\|^{-m_u}
 &\le C_\epsilon e^{(r_u(m_u)+\epsilon)t},\\
J_t(x)^{1/2}\|T_t(x)\|\,\|(d\varphi_t(x)|_{E_u(x)})^{-1}\|^{m_s}
 &\le C_\epsilon e^{(r_s(m_s)+\epsilon)t}.
\end{aligned}
$$

Here $E_s,E_u$ are the stable and unstable tangent bundles of positive rank, all map norms are operator norms, and $\theta>0$ is a common rate of exponential contraction on $E_s$ in forward time and $E_u$ in backward time.

**Lemma.** There is a constant $C_1$ depending only on the lift such that, for all $m_u\le 0\le m_s$,

$$
r_u(m_u)\le C_1+\theta m_u,\qquad r_s(m_s)\le C_1-\theta m_s.
$$

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Semiclassical absorption for Anosov lifts](semiclassical-absorption-for-anosov-lifts.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §2.3.1, (2.8)–(2.9) and the transport bound following (2.9); §3.3, Definition 3.5 and (3.13)–(3.15).
