# Jacobian at the constant growth path

Assume Assumptions 1 and 2, $\varepsilon \ne 1$, and $\rho - n > (1 - \theta)m_1/\alpha_1$ (the page assumes the strict inequality; the source's Assumption 3 is weak). Write the
[normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md) as $\dot x = f(x)$ with $x = (c, \chi, \kappa)$, and let
$x^* = (c^*, \chi^*, 1)$ with $c^*, \chi^*$ as in [asymptotic growth along a constant growth path](asymptotic-growth-along-a-constant-growth-path.md).

Then $f(x^*) = 0$, and the Jacobian has the form

$$J(x^*) = \begin{pmatrix}0 & a_{c\chi} & a_{c\kappa}\\ -1 & a_{\chi\chi} & a_{\chi\kappa}\\ 0 & 0 & a_{\kappa\kappa}\end{pmatrix},\qquad a_{\kappa\kappa} = -(1 - \varepsilon)\omega,$$

where $\omega = m_2 - (\alpha_2/\alpha_1)m_1$. Under Assumption 2, $a_{\kappa\kappa} < 0$, so $a_{\kappa\kappa}$ is a negative eigenvalue of $J(x^*)$.

The source states the Jacobian structure and $a_{\kappa\kappa}$ in the proof of its Theorem 2. Its conclusion that the constant growth path is locally saddle-path stable, with a two-dimensional stable manifold, is not stated here.

## Depends on

- [Normalized dynamics of the two-sector economy](normalized-dynamics-of-the-two-sector-economy.md)
- [Asymptotic growth along a constant growth path](asymptotic-growth-along-a-constant-growth-path.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and V. Guerrieri, "Capital deepening and nonbalanced economic growth", *Journal of Political Economy* 116(3):467–498, 2008, <https://doi.org/10.1086/589523>, Section II.E, Theorem 2 with its proof, equation (38) (printed pp.484–485).
