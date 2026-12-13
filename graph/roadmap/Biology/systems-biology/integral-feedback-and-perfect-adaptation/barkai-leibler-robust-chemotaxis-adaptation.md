# Barkai–Leibler robust exact adaptation theorem for bacterial chemotaxis

This node covers the robust exact adaptation of N. Barkai and S. Leibler (1997) and its integral-feedback interpretation by T.-M. Yi, Y. Huang, M. I. Simon, and J. Doyle (2000) for the *Escherichia coli* chemotaxis receptor-methylation network. Receptor complexes are distributed across methylation states $m \in \{0, 1, \dots, M\}$ with concentrations $x_m(t)$ and ligand-dependent active fractions $a_m(L) \in [0, 1]$; CheR methylates *inactive* receptors (or works at zero-order saturation) and CheB demethylates only *active* receptors. Let $X_{\text{tot}} = \sum_m x_m$ be the total receptor concentration, which is conserved, $A(t) = \sum_m a_m(L) x_m(t)$ the total receptor activity, and $M_{\text{tot}}(t) = \sum_m m\, x_m(t)$ the total methylation. The Barkai–Leibler structural condition makes the methylation balance depend on the state only through $A$ (modulo the boundary states $m = 0, M$):

$$
\frac{d M_{\text{tot}}}{dt} = k_R R\, (X_{\text{tot}} - A) - k_B B\, A \quad \text{(linear form)}, \qquad \frac{d M_{\text{tot}}}{dt} = k_R R - k_B B\, A \quad \text{(zero-order form)}.
$$

This is integral feedback: every steady state has the same activity $A^*$, whatever the ligand concentration $L$ and the active fractions $a_m(L)$. The value of $A^*$ depends on the form:

- linear form: $A^* = k_R R\, X_{\text{tot}} / (k_R R + k_B B)$;
- zero-order form: $A^* = k_R R / (k_B B)$, which requires $k_R R < k_B B\, X_{\text{tot}}$ for a steady state to exist, since $A \le X_{\text{tot}}$;
- saturated CheR with Michaelis–Menten demethylation of active receptors (maximal velocities $V_R, V_B$, constant $K_B$; Barkai and Leibler 1997, Box 1; Yi et al. 2000, Eq. (1)): $dM_{\text{tot}}/dt = V_R - V_B A/(K_B + A)$ and $A^* = K_B V_R / (V_B - V_R)$ when $V_R < V_B$.

Two robustness claims must be kept apart. What is robust is the *exactness* of adaptation: $A^*$ does not depend on $L$ or on the $a_m$, for all values of the kinetic parameters. The *value* of $A^*$ is not robust: it moves with $k_R R$ and $k_B B$ (and $X_{\text{tot}}$ in the linear form, or $V_R$, $V_B$, $K_B$ in the Michaelis–Menten form).

## Depends on

- [Integral feedback is necessary](has-integral-feedback-iff-has-perfect-ad.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Barkai–Leibler methylation-state ODE system on $m \in \{0, \dots, M\}$ and identification of the structural assumptions (activity-dependent demethylation, zero-order or inactive-only methylation, boundary neglect).
2. Proof of exact integral feedback: $\frac{d}{dt} \sum_m m x_m = f(A)$ independent of $L$, so the steady-state activity $A^*$ is the same for every ligand level and every choice of the $a_m(L)$, while it still depends on the kinetic parameters.
3. The internal-model characterization of Yi, Huang, Simon, and Doyle (2000): for linear (or linearized) systems, integral feedback is necessary and sufficient for robust perfect adaptation, as stated on [Integral feedback is necessary](has-integral-feedback-iff-has-perfect-ad.md); beyond the linear setting they argue necessity only.

## Sources

- N. Barkai and S. Leibler, "Robustness in simple biochemical networks", *Nature* 387 (1997), 913–917.
- T.-M. Yi, Y. Huang, M. I. Simon, and J. Doyle, "Robust perfect adaptation in bacterial chemotaxis through integral feedback control", *Proceedings of the National Academy of Sciences* 97 (2000), 4649–4653.
