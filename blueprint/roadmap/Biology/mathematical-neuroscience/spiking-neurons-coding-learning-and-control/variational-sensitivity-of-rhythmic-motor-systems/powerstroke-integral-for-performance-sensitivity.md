# Powerstroke integral for performance sensitivity

This page concerns a rhythmic neuromechanical system that alternates a powerstroke, during which it makes progress, with a recovery. It asks how the task performance, which is the mean rate of progress over a limit cycle, responds to a small sustained change of a parameter. The answer is written as an integral over the unperturbed powerstroke.

**Setting.** Let $\dot z = F_\kappa(z)$, $z = (a, x)$ (neural and mechanical variables, coupled through motor output and sensory feedback), have for each parameter $\kappa$ in an interval $I$ an asymptotically stable limit cycle $\gamma_\kappa$ of period $T_\kappa$. The field $F_\kappa$ may be piecewise smooth across surfaces separating phases. Let $q_\kappa(\cdot)$ be the instantaneous rate of progress and define the progress per cycle and the task performance

$$y_\kappa = \int_0^{T_\kappa} q_\kappa(\gamma_\kappa(t))\,dt, \qquad Q(\kappa) = \frac{y_\kappa}{T_\kappa}.$$

In a **powerstroke–recovery** system, $t = 0$ is the start of the powerstroke of duration $T^{ps}_\kappa$, and $q_\kappa \equiv 0$ during the recovery of duration $T^{re}_\kappa = T_\kappa - T^{ps}_\kappa$. The **sensitivity** to a sustained perturbation $\kappa_0 \to \kappa_0 + \epsilon$ is $S = \partial Q/\partial\kappa(\kappa_0)$, and $S = 0$ means first-order performance homeostasis.

Write $\gamma_\epsilon$, $T_\epsilon$, $T^{ps}_\epsilon$ and $T^{re}_\epsilon$ for the quantities at $\kappa_0 + \epsilon$. Write $\gamma_0$, $T_0$ and $q_0$ for the quantities at $\kappa_0$. Expand $T^{i}_\epsilon = T^{i}_0 + \epsilon\,T^{i}_1 + O(\epsilon^2)$ for $i \in \{ps, re\}$, and $T_\epsilon = T_0 + \epsilon\,T_1 + O(\epsilon^2)$. Here $\nabla q_0$ is the gradient of $q_0$ with respect to the state. The term $\partial_\kappa q_\kappa(\gamma_0)$ is the derivative of $q_\kappa$ with respect to the parameter at $\kappa_0$. Both are evaluated along $\gamma_0(t)$.

**Infinitesimal shape response curve (iSRC).** Take the time rescaling $\tau_\epsilon$ linear within each phase: $\tau_\epsilon(t) = (T^{ps}_\epsilon/T^{ps}_0)\,t$ on $[0, T^{ps}_0)$ and $\tau_\epsilon(t) = T^{ps}_\epsilon + (T^{re}_\epsilon/T^{re}_0)(t - T^{ps}_0)$ on $[T^{ps}_0, T_0)$. This rescaling maps $[0,T_0)$ monotonically onto $[0,T_\epsilon)$. Write $\gamma_\epsilon(\tau_\epsilon(t)) = \gamma_0(t) + \epsilon\,\gamma_1(t) + O(\epsilon^2)$. The formula below depends on the rescaling, and it uses the iSRC $\gamma_1$ of this phase-wise linear rescaling.

**Theorem.** With $\beta_0 = T_0^{ps}/T_0$ and $\beta_1 = (T_1^{ps}T_0 - T_0^{ps}T_1)/T_0^2$,

$$\frac{\partial Q}{\partial\kappa}(\kappa_0) = \frac{1}{T_0^{ps}}\int_0^{T_0^{ps}} \Bigl[\beta_0\bigl(\nabla q_0(\gamma_0)\cdot\gamma_1 + \partial_\kappa q_\kappa(\gamma_0)\bigr) + \beta_1\, q_0(\gamma_0)\Bigr] dt.$$

## Expansion

The formula differentiates the powerstroke average directly. It splits the change into a shape term (the perturbed trajectory and the explicit parameter dependence of $q$) and a timing term (the shift $\beta_1$ in the powerstroke's share of the cycle). Because $S$ is linear in the iSRC and lTRC, which depend on the feedback pathway through $F$, the formula compares candidate sensory feedback functions without simulating each perturbed cycle.

## Sources

- Z. Yu, P. J. Thomas, "Variational analysis of sensory feedback mechanisms in powerstroke-recovery systems", Biological Cybernetics 118 (2024) 277–309, Sec. 2.3, Eq. (10), and Appendix C.3, <https://doi.org/10.1007/s00422-024-00996-x>, PMCID PMC11588830.
