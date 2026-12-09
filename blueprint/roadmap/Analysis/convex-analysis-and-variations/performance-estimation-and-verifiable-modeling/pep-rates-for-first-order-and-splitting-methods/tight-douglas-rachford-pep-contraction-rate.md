# Tight PEP contraction factor of Douglas–Rachford splitting

When $A = \partial f$ for $f \in \mathcal{F}_{\mu, L}(H)$ ($0 < \mu < L < \infty$) and $B$ is maximally monotone, the exact worst-case contraction factor of Douglas–Rachford splitting with step $\gamma > 0$ is $\max\!\bigl(\frac{1}{1 + \gamma\mu},\, \frac{\gamma L}{1 + \gamma L}\bigr)$, minimized at $\gamma^\star = 1/\sqrt{\mu L}$ with optimal factor $\frac{\sqrt{L}}{\sqrt{L} + \sqrt{\mu}}$.

Let $H$ be a real Hilbert space, let $0 < \mu < L < \infty$, let $f \in \mathcal{F}_{\mu, L}(H)$ with $A = \nabla f$, let $B \colon H \rightrightarrows H$ be maximally monotone, and let $\gamma > 0$.

For **Peaceman–Rachford splitting**, the reflected resolvent $R_{\gamma A}$ and hence $T_{\text{PR}} = R_{\gamma B} R_{\gamma A}$ are contractions on $H$ with exact worst-case Lipschitz constant

$$
r_{\text{PR}}(\gamma) := \max\!\left(\frac{1 - \gamma\mu}{1 + \gamma\mu},\; \frac{\gamma L - 1}{\gamma L + 1}\right) \in (0, 1),
$$

minimized at $\gamma^\star = 1/\sqrt{\mu L}$ with value $\frac{\sqrt{L} - \sqrt{\mu}}{\sqrt{L} + \sqrt{\mu}}$.

For **Douglas–Rachford splitting**, $T_{\text{DR}} = \frac{1}{2}(I + R_{\gamma B} R_{\gamma A})$ satisfies

$$
\|T_{\text{DR}}(z) - T_{\text{DR}}(z')\| \le \rho_{\text{DR}}(\gamma)\,\|z - z'\| \qquad \forall z, z' \in H, \qquad \rho_{\text{DR}}(\gamma) := \max\!\left(\frac{1}{1 + \gamma\mu},\; \frac{\gamma L}{1 + \gamma L}\right),
$$

minimized at $\gamma^\star = 1/\sqrt{\mu L}$ with exact value $\rho_{\text{DR}}(\gamma^\star) = \frac{1}{1 + \sqrt{\mu/L}} = \frac{\sqrt{L}}{\sqrt{L} + \sqrt{\mu}}$.

When $H \neq \{0\}$, the bound $\rho_{\text{DR}}(\gamma)$ is **exact**: $B \equiv 0$ with $f(x) = \frac{\mu}{2}\|x\|^2$ attains $\frac{1}{1 + \gamma\mu}$, while $B = N_{\{0\}}$ (normal cone of $\{0\}$, so $R_{\gamma B} = -I$) with $f(x) = \frac{L}{2}\|x\|^2$ attains $\frac{\gamma L}{1 + \gamma L}$. Proof uses the combined shifted-cocoercive condition for $A = \nabla f$ ($f \in \mathcal{F}_{\mu, L}$, Giselsson–Boyd 2017) together with maximal monotonicity of $B$, certified in the operator-splitting PEP SDP of Ryu–Taylor–Bergeling–Giselsson (2020), and strictly improves over the broader class where $A$ is merely $\mu$-strongly monotone and $L$-Lipschitz without being a gradient.

## Depends on

- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)
- [Exact interpolation conditions for maximally monotone operators](../function-and-operator-interpolation/monotone-operator-interpolation-conditions.md)
- [Exact interpolation conditions for cocoercive and strongly monotone operators](../function-and-operator-interpolation/cocoercive-and-strongly-monotone-operator-interpolation.md)
- [Dual PEP feasibility yields a finite sum-of-squares proof certificate](../performance-estimation-semidefinite-framework/dual-pep-weak-duality-and-sos-proof-certificate.md)

## Proof depends on

- [Exact interpolation conditions for maximally monotone operators](../function-and-operator-interpolation/monotone-operator-interpolation-conditions.md)
- [Exact interpolation conditions for cocoercive and strongly monotone operators](../function-and-operator-interpolation/cocoercive-and-strongly-monotone-operator-interpolation.md)
- [Douglas–Rachford splitting operator](douglas-rachford-splitting-definition.md)

## Sources

- P. Giselsson and S. Boyd, "Linear convergence and metric selection for Douglas–Rachford splitting and ADMM," *IEEE Transactions on Automatic Control* 62(2):532–544, 2017, Theorem 1 and Corollary 1, [doi:10.1109/TAC.2016.2564160](https://doi.org/10.1109/TAC.2016.2564160).
- E. K. Ryu, A. B. Taylor, C. Bergeling, and P. Giselsson, "Operator splitting performance estimation: tight contraction factors and optimal parameter selection," *SIAM Journal on Optimization* 30(3):2251–2271, 2020, Theorem 1 and Section 4, [doi:10.1137/19M1304854](https://doi.org/10.1137/19M1304854).
