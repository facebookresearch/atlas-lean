# The Clausius–Mossotti relation

If each molecule of a dense isotropic dielectric is polarized by the local field $E + P/(3\epsilon_0)$, the dielectric constant satisfies $(\kappa - 1)/(\kappa + 2) = N\alpha/3$.

Let $N > 0$ be the number of molecules per unit volume and $\alpha$ the molecular polarizability in the convention $p = \alpha\epsilon_0 E_{\mathrm{local}}$ (so $\alpha$ has the dimension of volume). Suppose the polarization $P$ and the macroscopic field $E \ne 0$ satisfy the Lorentz local-field relation

$$P = N\alpha\epsilon_0 \Big(E + \frac{P}{3\epsilon_0}\Big)$$

and the constitutive relation $P = (\kappa - 1)\epsilon_0 E$ of the dielectric constant $\kappa$. If $N\alpha \ne 3$, then

$$\kappa - 1 = \frac{N\alpha}{1 - N\alpha/3}, \qquad \text{equivalently} \qquad \frac{\kappa - 1}{\kappa + 2} = \frac{N\alpha}{3} .$$

If $N\alpha = 3$, no pair $(P, E)$ with $E \ne 0$ satisfies the local-field relation. As $N\alpha \to 0$, $\kappa - 1 = N\alpha + O((N\alpha)^2)$, the dilute-gas value.

## Depends on

None.

## Proof depends on

None.

## Expansion

The local-field relation reads $P(1 - N\alpha/3) = N\alpha\epsilon_0 E$. For $N\alpha \ne 3$ divide; for $N\alpha = 3$ it forces $E = 0$. With $x = N\alpha$, $\kappa = (3 + 2x)/(3 - x)$, so $\kappa + 2 = 9/(3 - x)$ and $\kappa - 1 = 3x/(3 - x)$. The factor $1/3$ is the field of a uniformly polarized sphere removed to make a spherical hole around the molecule; that cavity-field computation, Eqs. (11.22)–(11.25) of the source, is the physical hypothesis here.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 11-4, Eqs. (11.24)–(11.25), and Section 11-5, Eqs. (11.26)–(11.29); free online edition, California Institute of Technology, [Chapter 11](https://www.feynmanlectures.caltech.edu/II_11.html).
