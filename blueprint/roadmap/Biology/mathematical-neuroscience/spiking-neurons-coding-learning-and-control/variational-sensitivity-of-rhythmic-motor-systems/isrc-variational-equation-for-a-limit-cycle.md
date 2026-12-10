# iSRC variational equation for a limit cycle

This page concerns a stable limit cycle of a parameterized neuromechanical system. It asks how the shape of the cycle shifts under a small sustained change of the parameter, once the perturbed cycle is rescaled in time to match the unperturbed one. It names the equation that this first-order shape shift, the infinitesimal shape response curve, solves.

**Setting.** Let $\dot z = F_\kappa(z)$, $z = (a, x)$ (neural and mechanical variables, coupled through motor output and sensory feedback), have for each parameter $\kappa$ in an interval $I$ an asymptotically stable limit cycle $\gamma_\kappa$ of period $T_\kappa$. The field $F_\kappa$ may be piecewise smooth across surfaces separating phases. Fix $\kappa_0 \in I$ and a sustained perturbation $\kappa_0 \to \kappa_\epsilon = \kappa_0 + \epsilon$. Write $\gamma_\epsilon$ and $T_\epsilon$ for $\gamma_{\kappa_\epsilon}$ and $T_{\kappa_\epsilon}$, and write $\gamma_0$, $T_0$ and $F_0$ for the quantities at $\kappa_0$. Here $DF_0$ is the Jacobian matrix of $F_0$ with respect to $z$. The term $\partial_\kappa F_\kappa(\gamma_0(t))\big|_{\kappa_0}$ is the derivative of the vector field with respect to the parameter at $\kappa_0$, evaluated along $\gamma_0$.

**Infinitesimal shape response curve (iSRC).** Take a monotone time rescaling $\tau_\epsilon$ mapping $[0,T_0)$ onto $[0,T_\epsilon)$, and write $\gamma_\epsilon(\tau_\epsilon(t)) = \gamma_0(t) + \epsilon\,\gamma_1(t) + O(\epsilon^2)$. The first-order shape shift $\gamma_1$ is the iSRC. Let $p_\epsilon$ and $p_0$ be the points where $\gamma_\epsilon$ and $\gamma_0$ cross a smooth section that is transverse to both cycles.

**Theorem.** Then $\gamma_1$ solves

$$\dot\gamma_1 = DF_0(\gamma_0(t))\,\gamma_1 + \nu_1(t)\,F_0(\gamma_0(t)) + \partial_\kappa F_\kappa(\gamma_0(t))\big|_{\kappa_0}, \qquad \nu_1 = \partial_\epsilon\partial_t \tau_\epsilon\big|_{\epsilon=0},$$

with $\gamma_1(0)$ the displacement of the cycle's crossing point on a transverse section, $\gamma_1(0) = \lim_{\epsilon\to 0}(p_\epsilon - p_0)/\epsilon$.

## Sources

- Z. Yu, P. J. Thomas, "Variational analysis of sensory feedback mechanisms in powerstroke-recovery systems", Biological Cybernetics 118 (2024) 277–309, Sec. 2.2, Eqs. (6)–(8), and Appendix C.2, <https://doi.org/10.1007/s00422-024-00996-x>, PMCID PMC11588830.
