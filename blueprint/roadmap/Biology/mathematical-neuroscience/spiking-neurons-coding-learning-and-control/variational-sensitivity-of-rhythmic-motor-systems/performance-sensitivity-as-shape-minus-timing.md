# Performance sensitivity as shape minus timing

This page concerns a rhythmic neuromechanical system that alternates a powerstroke, during which it makes progress, with a recovery. It asks how the task performance, which is the progress per cycle divided by the period, responds to a small sustained change of a parameter. The answer is written in terms of the first-order changes of the progress per cycle and of the period.

**Setting.** Let $\dot z = F_\kappa(z)$, $z = (a, x)$ (neural and mechanical variables, coupled through motor output and sensory feedback), have for each parameter $\kappa$ in an interval $I$ an asymptotically stable limit cycle $\gamma_\kappa$ of period $T_\kappa$. The field $F_\kappa$ may be piecewise smooth across surfaces separating phases. Let $q_\kappa(\cdot)$ be the instantaneous rate of progress and define the progress per cycle and the task performance

$$y_\kappa = \int_0^{T_\kappa} q_\kappa(\gamma_\kappa(t))\,dt, \qquad Q(\kappa) = \frac{y_\kappa}{T_\kappa}.$$

In a **powerstroke–recovery** system, $t = 0$ is the start of the powerstroke of duration $T^{ps}_\kappa$, and $q_\kappa \equiv 0$ during the recovery of duration $T^{re}_\kappa = T_\kappa - T^{ps}_\kappa$. The **sensitivity** to a sustained perturbation $\kappa_0 \to \kappa_0 + \epsilon$ is $S = \partial Q/\partial\kappa(\kappa_0)$, and $S = 0$ means first-order performance homeostasis.

Write $y_\epsilon$, $T_\epsilon$ and $T^{i}_\epsilon$ for the quantities at $\kappa_0 + \epsilon$, and $y_0$, $T_0$ and $T^{i}_0$ for those at $\kappa_0$. Expand each phase duration as $T^{i}_\epsilon = T^{i}_0 + \epsilon\,T^{i}_1 + O(\epsilon^2)$ for $i \in \{ps, re\}$. Let $Q_0 = Q(\kappa_0) = y_0/T_0$.

**Theorem.** Expanding $y_\epsilon = y_0 + \epsilon y_1 + O(\epsilon^2)$ and $T_\epsilon = T_0 + \epsilon T_1 + O(\epsilon^2)$ with $T_1 = T_1^{ps} + T_1^{re}$,

$$\frac{\partial Q}{\partial\kappa}(\kappa_0) = Q_0\left(\frac{y_1}{y_0} - \frac{T_1}{T_0}\right).$$

## Expansion

The formula is the quotient rule applied to $Q = y/T$. Performance is robust exactly when the relative change in progress per cycle cancels the relative change in period. The first change is a shape effect, read off the mechanical component of the iSRC over the powerstroke. The second is a timing effect, computed phase by phase from the lTRC. Because $S$ is linear in the iSRC and lTRC, which depend on the feedback pathway through $F$, the formula compares candidate sensory feedback functions without simulating each perturbed cycle.

## Sources

- Z. Yu, P. J. Thomas, "Variational analysis of sensory feedback mechanisms in powerstroke-recovery systems", Biological Cybernetics 118 (2024) 277–309, Sec. 2.3, Eqs. (11)–(12), <https://doi.org/10.1007/s00422-024-00996-x>, PMCID PMC11588830.
