# Routh–Hurwitz stability of endemic equilibria

This page studies the endemic equilibria of a two-stage contagion model with renewal. It asks for a condition on the linearization at such an equilibrium that makes the equilibrium locally stable.

**Model.** A normalized population $S+W+I+R=1$ of susceptibles $S$, weakened individuals $W$, infectious promoters $I$ and inactive individuals $R$ evolves by

$$
\begin{aligned}
S'&=-\beta IS+\gamma W+\eta R, & W'&=(1-\rho)\beta IS-\beta IW-\gamma W,\\
I'&=\beta IW+\rho\beta IS-\alpha I, & R'&=\alpha I-\eta R,
\end{aligned}
$$

with contact rate $\beta>0$, probability $\rho\in(0,1)$ that a contact infects directly (otherwise it weakens), fading rate $\gamma>0$ of weakness, inactivation rate $\alpha>0$ and waning rate $\eta>0$ (second-stage contact rate taken equal to $\beta$). Assume $\gamma\ge\alpha$. Using $W=1-S-I-R$ gives the three-dimensional system

$$
\begin{aligned}
S'&=-\beta IS+\gamma(1-S-I-R)+\eta R,\\
I'&=\rho\beta IS-\alpha I+\beta I(1-S-I-R),\\
R'&=\alpha I-\eta R
\end{aligned}
$$

in $(S,I,R)$, with Jacobian

$$
J=\begin{pmatrix}
-\beta I-\gamma & -\beta S-\gamma & \eta-\gamma\\
(\rho-1)\beta I & \beta\bigl((\rho-1)S+1-2I-R\bigr)-\alpha & -\beta I\\
0 & \alpha & -\eta
\end{pmatrix}.
$$

An endemic equilibrium $\mathcal E^*$ is an equilibrium with $I\ne0$. Its characteristic polynomial is $\det(\lambda\,\mathrm{Id}-J|_{\mathcal E^*})=\lambda^3+a_2\lambda^2+a_1\lambda+a_0$, which defines the coefficients $a_2$, $a_1$ and $a_0$.

**Theorem.** An endemic equilibrium is locally asymptotically stable when its characteristic polynomial $\lambda^3+a_2\lambda^2+a_1\lambda+a_0$ satisfies the Routh–Hurwitz conditions $a_2>0$, $a_0>0$, $a_1a_2>a_0$.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Sources

- J. Heidecke and M. V. Barbarossa, "When ideas go viral: complex bifurcations in a two-stage transmission model", arXiv:2011.08792 (2020), Section 2, Theorem 2.5, <https://doi.org/10.48550/arXiv.2011.08792>.
