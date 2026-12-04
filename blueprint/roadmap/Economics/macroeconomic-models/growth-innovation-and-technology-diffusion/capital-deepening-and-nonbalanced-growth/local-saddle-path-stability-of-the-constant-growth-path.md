# Jacobian at the constant growth path

Assume Assumptions 1 and 2, $\varepsilon \ne 1$, and $\rho - n > (1 - \theta)m_1/\alpha_1$. Write the
[normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md) as $\dot x = f(x)$ with $x = (c, \chi, \kappa)$, and let
$x^* = (c^*, \chi^*, 1)$ with $c^*, \chi^*$ as in [asymptotic growth along a constant growth path](asymptotic-growth-along-a-constant-growth-path.md).

Then $f(x^*) = 0$, and the Jacobian has the form

$$J(x^*) = \begin{pmatrix}0 & a_{c\chi} & a_{c\kappa}\\ -1 & a_{\chi\chi} & a_{\chi\kappa}\\ 0 & 0 & a_{\kappa\kappa}\end{pmatrix},\qquad a_{\kappa\kappa} = -(1 - \varepsilon)\omega,$$

where $\omega = m_2 - (\alpha_2/\alpha_1)m_1$. Under Assumption 2, $a_{\kappa\kappa} < 0$, so $a_{\kappa\kappa}$ is a negative eigenvalue of $J(x^*)$.

*Proof.*

*Smoothness and rest point.* Near $\kappa = 1$, $\eta$ and $\lambda$ are smooth in $\kappa$, and the denominator $(1 - \varepsilon)^{-1} + \Delta(\kappa - \lambda)$ tends to $(1 - \varepsilon)^{-1} \ne 0$, so $f$
is $C^1$. At $x^*$, $\dot\kappa = 0$ because of the factor $1 - \kappa$, and $\dot\chi = \dot c = 0$ by the formulas for $c^*$ and $\chi^*$.

*Jacobian entries.*

- *Row of $\dot\kappa$.* It vanishes in its first two entries because of the factor $1 - \kappa$. Differentiating in $\kappa$ at $\kappa = 1$, where $\dot\chi/\chi = 0$ and $\lambda = 1$, gives
  $a_{\kappa\kappa} = -\omega/(1 - \varepsilon)^{-1}$.

- *Row of $\dot c$.* The entry $\partial\dot c/\partial c$ is the bracket of the $\dot c/c$ equation, which is $0$ at $x^*$. The entry $a_{c\chi}$ is $c^*/\theta$ times the $\chi$-derivative of the
  marginal product of capital.

- *Row of $\dot\chi$.* $\partial\dot\chi/\partial c = -1$.

*Sign.* $a_{\kappa\kappa} < 0$ under Assumption 2, and $a_{\kappa\kappa}$ is an eigenvalue because the last row of $J(x^*)$ is $(0, 0, a_{\kappa\kappa})$. $\square$

The source states the Jacobian structure and $a_{\kappa\kappa}$ in the proof of its Theorem 2. Its conclusion that the constant growth path is locally saddle-path stable, with a two-dimensional stable manifold, is not stated here. The proof is this page's own.

## Depends on

- [Normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
- [Asymptotic growth along a constant growth path](asymptotic-growth-along-a-constant-growth-path.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.E, Theorem 2 with its proof, equation (38) (printed pp.484–485).
