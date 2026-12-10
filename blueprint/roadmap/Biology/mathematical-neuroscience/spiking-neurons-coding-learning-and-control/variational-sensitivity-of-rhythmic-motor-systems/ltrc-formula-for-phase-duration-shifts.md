# lTRC formula for phase-duration shifts

This page concerns the time that a trajectory of a piecewise smooth limit cycle spends in one phase of its motion. It asks how that phase duration changes to first order under a small sustained change of the system's parameter. It uses the local timing response curve, which is the gradient of the time remaining in the phase.

**Setting.** Let $\dot z = F_\kappa(z)$, $z = (a, x)$ (neural and mechanical variables, coupled through motor output and sensory feedback), have for each parameter $\kappa$ in an interval $I$ an asymptotically stable limit cycle $\gamma_\kappa$ of period $T_\kappa$. The field $F_\kappa$ may be piecewise smooth across surfaces separating phases. In a **powerstroke–recovery** system, $t = 0$ is the start of the powerstroke of duration $T^{ps}_\kappa$, and the recovery has duration $T^{re}_\kappa = T_\kappa - T^{ps}_\kappa$. Fix $\kappa_0 \in I$ and a sustained perturbation $\kappa_0 \to \kappa_0 + \epsilon$. Write $\gamma_0$ and $F_0$ for the cycle and the field at $\kappa_0$, and $DF_0$ for the Jacobian matrix of $F_0$ with respect to $z$. For a phase $i \in \{ps, re\}$, expand its duration as $T^{i}_{\kappa_0+\epsilon} = T^{i}_0 + \epsilon\,T^{i}_1 + O(\epsilon^2)$.

The unperturbed cycle $\gamma_0$ enters phase $i$ at the point $z^{in}_0$ at time $t^{in}$, and it leaves phase $i$ at the point $z^{out}_0$ at time $t^{out}$. The points $z^{in}_\kappa$ and $z^{out}_\kappa$ are the entry and exit points of $\gamma_\kappa$. The terms $\partial_\kappa z^{in}_\kappa$, $\partial_\kappa z^{out}_\kappa$ and $\partial_\kappa F_\kappa(\gamma_0(t))$ are derivatives with respect to the parameter at $\kappa_0$.

**Theorem.** The gradient $\eta_i$ of the time remaining in phase $i$ (the local timing response curve, lTRC) solves the adjoint equation $\dot\eta_i = -DF_0(\gamma_0(t))^{\mathsf T}\eta_i$ with $\eta_i(z^{out}_0) = -n^{out}/\bigl((n^{out})^{\mathsf T} F_0(z^{out}_0)\bigr)$, where $n^{out}$ is normal to the exit surface. The first-order change of the phase duration is

$$T_1^{i} = \eta_i(z^{in}_0)\cdot\partial_\kappa z^{in}_\kappa - \eta_i(z^{out}_0)\cdot\partial_\kappa z^{out}_\kappa + \int_{t^{in}}^{t^{out}} \eta_i(\gamma_0(t))\cdot\partial_\kappa F_\kappa(\gamma_0(t))\,dt .$$

## Expansion

The lTRC boundary condition normalizes $\eta_i$ so that moving the exit point along the flow by one unit of time reduces the remaining time by one.

## Sources

- Z. Yu, P. J. Thomas, "Variational analysis of sensory feedback mechanisms in powerstroke-recovery systems", Biological Cybernetics 118 (2024) 277–309, Sec. 2.2, Eq. (9), and Appendix C.1, <https://doi.org/10.1007/s00422-024-00996-x>, PMCID PMC11588830.
