# Exponential utility maximization with closed constraints

Let $W$ be an $m$-dimensional Brownian motion on $[0, T]$ with its completed filtration. A bond has zero interest and $d \le m$ stocks follow $dS^i_t/S^i_t = b^i_t\,dt + \sigma^i_t\,dW_t$, with predictable uniformly bounded $b$ and $\sigma$, and $K I_d \ge \sigma\sigma^{\mathrm{tr}} \ge \varepsilon I_d$ for constants $K > \varepsilon > 0$; then

$$\theta_t = \sigma_t^{\mathrm{tr}}(\sigma_t\sigma_t^{\mathrm{tr}})^{-1}b_t$$

is uniformly bounded.

- For a closed set $C \subseteq \mathbb R^m$ and $a \in \mathbb R^m$, $\mathrm{dist}_C(a) = \min_{b \in C}|a - b|$ and $\Pi_C(a) = \{b \in C : |a - b| = \mathrm{dist}_C(a)\}$.
- Fix a closed set $\tilde C \subseteq \mathbb R^{1 \times d}$ and set $C_t(\omega) = \tilde C\sigma_t(\omega)$. A *strategy* is a predictable $\mathbb R^{1 \times m}$-valued process $p$ (amounts invested times volatility) with wealth $X^{(p)}_t = x + \int_0^t p_u(dW_u + \theta_u\,du)$.
- For $\alpha > 0$, the set $\mathcal A$ of *admissible strategies* consists of the $p$ with $E\int_0^T |p_t|^2\,dt < \infty$, $p_t \in C_t$ for $dt \otimes dP$-almost every $(t, \omega)$, and

    $$\{\exp(-\alpha X^{(p)}_\tau) : \tau \text{ a stopping time with values in } [0, T]\}$$

    uniformly integrable.

- For a bounded $\mathcal F_T$-measurable liability $F$, the *value function* is

    $$V(x) = \sup_{p \in \mathcal A} E\Big[-\exp\Big(-\alpha\Big(x + \int_0^T p_t(dW_t + \theta_t\,dt) - F\Big)\Big)\Big].$$

## Sources

- Y. Hu, P. Imkeller and M. Müller, "Utility maximization in incomplete markets", *The Annals of Applied Probability* 15(3):1691–1712, 2005, <https://doi.org/10.1214/105051605000000188>, read from the IMS electronic reprint arXiv:math/0508448v1, which differs from the original only in pagination and typographic detail: Section 1, (1), the definitions of $\theta$, $\mathrm{dist}_C$ and $\Pi_C$; Section 2, Definition 1, (3), Remark 5 and (5).
