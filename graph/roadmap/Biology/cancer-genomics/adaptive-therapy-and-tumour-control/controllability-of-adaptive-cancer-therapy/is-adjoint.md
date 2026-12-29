# Weak solution of the adjoint system

**Data.** Of the [data of the elastic phase-field control problem](control-problem.md) the following enter: the horizon $T$; the domain $\Omega \subseteq \mathbb R^d$ and the clamped part $\Gamma_D$ of its boundary; the constants $\beta, B, \kappa, \chi, \lambda_a, \lambda_p, \lambda_c$; the elasticity tensor $\mathcal C$ and the constant $d \times d$ matrices $\bar{\mathcal E}$ and $\mathcal E^*$; the potential $\Psi$, the functions $f, h, k : \mathbb R \to \mathbb R$ and $g : \mathbb R^{d \times d} \to \mathbb R$, and the weight $n(x, \cdot) : \mathbb R \to \mathbb R$ of the stress cost; the cost weights $\alpha_\Omega, \alpha_Q, \alpha_{\mathcal E}$ and the targets $\varphi_\Omega, \varphi_Q$.

Write $Q = (0,T) \times \Omega$, with the Lebesgue measure, and $\Sigma = (0,T) \times \partial\Omega$, with the product of the Lebesgue measure on $(0,T)$ and the normalized $(d-1)$-dimensional Hausdorff measure on $\partial\Omega$. For $d \times d$ matrices write $A : B = \sum_{i,j} A_{ij}B_{ij}$ and $(\mathcal C A)_{ij} = \sum_{k,l} \mathcal C_{ijkl}A_{kl}$. A vector field $v$ has the gradient $(\nabla v)_{ij} = \partial_j v_i$ and the strain $\mathcal E(v)_{ij} = \tfrac12(\partial_j v_i + \partial_i v_j)$.

Let $w = (w_1, w_2, w_3)$ be a [control](control.md) and $X$ a [state](state-4.md) with phase field $\varphi$, nutrient $\sigma$, displacement $u$ and stress $\mathcal W = \mathcal C(\mathcal E(u) - \bar{\mathcal E} - \varphi\,\mathcal E^*)$. The definition does not ask that $X$ solves the state system for $w$.

**Spaces.** Derivatives are weak derivatives. A [trace](is-trace.md) of $v \in H^1(\Omega)$ is a limit in $L^2(\partial\Omega)$ of smooth compactly supported functions on $\mathbb R^d$ that converge to $v$ in $H^1(\Omega)$. [$H^2_n(\Omega)$](is-h2-n.md) is the space of all $v \in H^2(\Omega)$ with $\partial_n v = 0$ on $\partial\Omega$, in the sense that $\int_\Omega (\Delta v\,\psi + \nabla v \cdot \nabla\psi) = 0$ for every smooth compactly supported $\psi$ on $\mathbb R^d$. [$X(\Omega)$](is-x.md) is the space of the vector fields $\eta$ with components in $H^1(\Omega)$ whose traces vanish almost everywhere on $\Gamma_D$.

**Definition.** Functions $p, q, r$ and a vector field $s$ of $(t, x)$ are a weak solution of the adjoint system for $w$ and $X$ if they have the following regularity and solve the following equations.

- $p \in L^2(0,T; H^2_n(\Omega))$, and $t \mapsto p(t)$ is continuous from $[0,T]$ into $L^2(\Omega)$ with $p(T) = \alpha_\Omega(\varphi(T) - \varphi_\Omega)$ almost everywhere in $\Omega$;
- $q \in L^2(Q)$;
- $r \in L^2(0,T; H^1(\Omega))$ with a trace $r_\Gamma \in L^2(\Sigma)$ and, if $\beta > 0$, $t \mapsto r(t)$ is continuous from $[0,T]$ into $L^2(\Omega)$ with $r(T) = 0$;
- the components of $s$ are in $L^2(0,T; H^1(\Omega))$ with traces in $L^2(\Sigma)$ that vanish almost everywhere on $(0,T) \times \Gamma_D$.

For every $\theta \in C_c^\infty((0,T))$ and every $\zeta \in H^2_n(\Omega)$,

$$\int_Q \big(\theta'\,p\,\zeta - \theta\,q\,\Delta\zeta + \theta\,(\mathcal G - f_1)\,\zeta\big) = 0.$$

For every $\theta \in C_c^\infty((0,T))$ and every $\zeta \in H^1(\Omega)$,

$$\int_Q \theta\,\big(-q\,\zeta + \nabla p \cdot \nabla\zeta\big) = 0,$$

and, for every trace $\zeta_\Gamma$ of $\zeta$,

$$\int_Q \big(\beta\,\theta'\,r\,\zeta + \theta\,(\nabla r \cdot \nabla\zeta + B\,r\,\zeta + \mathcal K\,\zeta)\big) + \int_\Sigma \theta\,\kappa\,r_\Gamma\,\zeta_\Gamma = 0.$$

For every $\theta \in C_c^\infty((0,T))$ and every $\eta \in X(\Omega)$,

$$\int_Q \theta\,\big(\mathcal C(\mathcal E(s) + \mathcal H) : \nabla\eta + \alpha_{\mathcal E}\,n(x, \varphi)\,\mathcal C\mathcal W : \nabla\eta\big) = 0.$$

Here $\mathcal G$ is the [coupling term of the adjoint phase equation](adj-g.md) at the doses $w_2(t), w_3(t)$, the values of $\varphi, \sigma, \mathcal W, p, q, r$ and the strain $\mathcal E(s)$, and

$$\begin{aligned} f_1 &= \alpha_Q(\varphi - \varphi_Q) + \tfrac{\alpha_{\mathcal E}}{2}\,\partial_\varphi n(x, \varphi)\,(\mathcal W : \mathcal W) - \alpha_{\mathcal E}\,n(x, \varphi)\,\mathcal W : \mathcal C\mathcal E^*, \\ \mathcal K &= \lambda_c\,h(\varphi)\,r - \lambda_p\,f(\varphi)\,g(\mathcal W)\,p - \chi\,q, \qquad \mathcal H = q\,\mathcal E^* + \lambda_p\,p\,\sigma\,f(\varphi)\,g'(\mathcal W), \end{aligned}$$

with the [matrix $g'(\mathcal W)$ of the partial derivatives](tensor-deriv.md) of $g$. A derivative of $\Psi$, $f$, $g$, $h$, $k$ or $n(x, \cdot)$ counts as $0$ at a point where it does not exist, and an integral counts as $0$ if its integrand is not integrable.

The system is (4.15) with its weak form (4.16) in the source, with the time derivative moved onto the test function, except for two signs. One is in $\mathcal G$, see [its page](adj-g.md). The other is in the last equation, the weak form of $f_2 = \operatorname{div}(\mathcal C(\mathcal E(s) + \mathcal H))$ in (4.15) with $f_2 = -\operatorname{div}(\alpha_{\mathcal E}\,n(\cdot, \varphi)\,\mathcal C\mathcal W)$. The source prints $(\mathcal C(\mathcal E(s) + \mathcal H), \nabla\eta) - (f_2, \eta)$ in (4.16), which has the opposite sign in the second term. The plus sign is the one that the derivative of the cost needs: the variation $v$ of the displacement enters it through $\alpha_{\mathcal E}\,n(x, \varphi)\,\mathcal W : \mathcal C\mathcal E(v)$.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), (4.15) and Theorem 6, (4.16).
