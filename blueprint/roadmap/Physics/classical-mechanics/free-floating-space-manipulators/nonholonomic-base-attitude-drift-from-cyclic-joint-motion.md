# Nonholonomic base-attitude drift (geometric phase) from cyclic joint motion

Executing a closed cyclic joint path $\theta(T) = \theta(0)$ under zero angular momentum produces a net spacecraft base rotation $R_0(T) = R_0(0) g(\gamma) \in \mathrm{SO}(3)$ given by the path-ordered exponential of the mechanical connection $A(\theta)$, proportional at leading order to the integrated curvature 2-form over the loop.

Consider a zero-momentum free-floating space manipulator on $\mathrm{SO}(3) \times \mathcal{Q}_m$ ($n \ge 2$) obeying the kinematic reconstruction equation $\dot R_0(t) = R_0(t)\bigl[-A(\theta(t))\dot\theta(t)\bigr]_\times$, where $A(\theta) = \tilde H_\omega(\theta)^{-1}\tilde H_{\omega m}(\theta) \in \mathbb{R}^{3\times n}$ is the mechanical connection. Let $\gamma : [0, T] \to \mathcal{Q}_m$ be a piecewise-$C^1$ **closed joint-space loop** ($\gamma(T) = \gamma(0) = \bar\theta$).

**Theorem (Geometric phase / holonomy of cyclic joint motions).**
1. **Path-ordered holonomy and reparameterization invariance.** The net base attitude change $g(\gamma) = R_0(0)^{-1} R_0(T) \in \mathrm{SO}(3)$ is independent of the initial attitude $R_0(0)$ and invariant under every orientation-preserving time reparameterization $\gamma \circ \varphi$ ($\dot\varphi > 0$) — it depends solely on the oriented geometric curve $\gamma$ in joint space $\mathcal{Q}_m$ (the **geometric phase** or **holonomy** of the connection $A$).
2. **Small-loop curvature expansion.** Let $\gamma_\varepsilon$ be the closed rectangular loop in the $(\theta_j, \theta_k)$-plane of side lengths $\varepsilon_j, \varepsilon_k > 0$ anchored at $\bar\theta$ (sweeping $+\varepsilon_j e_j$, $+\varepsilon_k e_k$, $-\varepsilon_j e_j$, $-\varepsilon_k e_k$). As $\varepsilon = \max(\varepsilon_j, \varepsilon_k) \to 0$, the net base rotation satisfies

$$
R_0(0)^{-1} R_0(T) = \exp\!\Bigl(\varepsilon_j \varepsilon_k \bigl[-F_{jk}(\bar\theta)\bigr]_\times + O(\varepsilon^3)\Bigr),
$$

where $F_{jk}(\bar\theta) = \partial_{\theta_j} a_k(\bar\theta) - \partial_{\theta_k} a_j(\bar\theta) - a_j(\bar\theta) \times a_k(\bar\theta)$ is the curvature 2-form of $A$. In particular, whenever $F_{jk}(\bar\theta) \neq 0$, arbitrarily small cyclic joint motions generate a strictly nonzero net base-attitude drift ($R_0(T) \neq R_0(0)$) while returning every joint to its starting angle with zero propellant expenditure.

**Proof.** Left-invariance of $\dot R_0 = R_0[-A(\theta)\dot\theta]_\times$ under $R_0 \mapsto Q R_0$ ($Q \in \mathrm{SO}(3)$) implies $R_0(t) = R_0(0)\,\tilde R(t)$ where $\tilde R(0) = I_3$ depends only on $\gamma$, so $g(\gamma) = \tilde R(T)$ is independent of $R_0(0)$. Under a strictly increasing $C^1$ reparameterization $t = \varphi(\tau)$, the chain rule multiplies both sides of $\frac{dR_0}{dt} = R_0[-A(\gamma(t))\dot\gamma(t)]_\times$ by $\dot\varphi(\tau)$, leaving $\frac{dR_0}{d\tau} = R_0[-A(\gamma(\varphi(\tau)))\frac{d(\gamma\circ\varphi)}{d\tau}]_\times$ invariant and hence preserving $g(\gamma)$. For the small rectangular loop $\gamma_\varepsilon$, composing the four flows $\exp(-\varepsilon_k X_k)\circ\exp(-\varepsilon_j X_j)\circ\exp(\varepsilon_k X_k)\circ\exp(\varepsilon_j X_j)$ at $(R_0(0), \bar\theta)$ and applying the Baker–Campbell–Hausdorff / Lie-bracket commutator expansion gives displacement $\varepsilon_j\varepsilon_k [X_j, X_k](R_0(0), \bar\theta) + O(\varepsilon^3) = \bigl(-\varepsilon_j\varepsilon_k R_0(0)[F_{jk}(\bar\theta)]_\times,\, 0\bigr) + O(\varepsilon^3)$.

## Depends on

- [Non-integrability of angular momentum conservation for spatial free-floating manipulators](non-integrability-of-angular-momentum-conservation.md)

## Proof depends on

- [Non-integrability of angular momentum conservation for spatial free-floating manipulators](non-integrability-of-angular-momentum-conservation.md)

## Sources

- J. E. Marsden, R. Montgomery, and T. Ratiu, *Reduction, symmetry, and phases in mechanics*, Memoirs of the American Mathematical Society 88(436) (1990), [doi:10.1090/memo/0436](https://doi.org/10.1090/memo/0436), Section 2 (Geometric phase and holonomy of mechanical connections).
- Y. Nakamura and R. Mukherjee, *Nonholonomic path planning of space robots via a bidirectional approach*, IEEE Transactions on Robotics and Automation 7(4) (1991), 500–514, [doi:10.1109/70.86080](https://doi.org/10.1109/70.86080), Sections III–IV (Cyclic joint motion attitude reorientation).
- G. C. Walsh and S. S. Sastry, *On reorienting linked rigid bodies using internal motions*, IEEE Transactions on Robotics and Automation 11(1) (1995), 139–146, [doi:10.1109/70.345946](https://doi.org/10.1109/70.345946), Section II.
