# Hush Two-State Model and Robin–Day Delocalization Threshold

In the symmetric two-state model of a mixed-valence system, the adiabatic ground surface has two minima (localized, Robin–Day class II) exactly when $2|H_{ab}|<\lambda$, and one minimum (delocalized, class III) otherwise; in class II the band maximum is $\lambda$ and the barrier is $(\lambda-2|H_{ab}|)^2/(4\lambda)$.

Let $x\in\mathbb{R}$ be a dimensionless charge-transfer coordinate, $\lambda>0$ the reorganization energy and $H_{ab}\in\mathbb{R}$ the electronic coupling, and write $H=|H_{ab}|$. The diabatic energies are $H_{aa}(x)=\lambda x^2$ and $H_{bb}(x)=\lambda(1-x)^2$, and the adiabatic energies are the eigenvalues of the matrix with diagonal $H_{aa},H_{bb}$ and off-diagonal $H_{ab}$:

$$
E_\pm(x)=\frac{H_{aa}+H_{bb}}{2}\pm\frac12\sqrt{(H_{bb}-H_{aa})^2+4H^2}.
$$

**Statement.** With $y=x-\tfrac12$, $E_-=\lambda y^2+\lambda/4-\sqrt{\lambda^2y^2+H^2}$, and:

1. If $2H<\lambda$, $E_-$ has exactly two global minima at $y=\pm\sqrt{\lambda^2/4-H^2}/\lambda$ and a local maximum at $y=0$; the thermal barrier is $E_-(\tfrac12)-\min E_-=(\lambda-2H)^2/(4\lambda)$, and the vertical gap at each minimum is $E_+-E_-=\lambda$, so the intervalence band maximum is $\nu_{\max}=\lambda$.
2. If $2H\ge\lambda$, $E_-$ has a unique minimum, at $y=0$ (charge delocalized), and the vertical gap there is $2H$.
3. Mulliken–Hush relation: if the diabatic states have dipole moments differing by $e\,r_{ab}$ along a common axis and vanishing diabatic transition dipole, then at every $x$ the adiabatic transition dipole satisfies $|\mu_{12}(x)|\,(E_+(x)-E_-(x))=H\,e\,r_{ab}$; in class II at the minima this reads $H=|\mu_{12}|\nu_{\max}/(e\,r_{ab})$.

## Context

The Hush model links the intervalence charge-transfer band of mixed-valence compounds to electronic coupling and reorganization energy, and the threshold $2|H_{ab}|=\lambda$ is the mathematical boundary between Robin–Day classes II and III. With a Gaussian band shape, item 3 yields the widely used working formula $H_{ab}=0.0206\sqrt{\nu_{\max}\varepsilon_{\max}\Delta\nu_{1/2}}/r_{ab}$ in spectroscopic units.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substituting $x=y+\tfrac12$ gives $H_{aa}+H_{bb}=2\lambda y^2+\lambda/2$ and $H_{bb}-H_{aa}=-2\lambda y$. Then $E_-'(y)=\lambda y\big(2-\lambda/\sqrt{\lambda^2y^2+H^2}\big)$ vanishes only at $y=0$ and, when $\lambda>2H$, where $\sqrt{\lambda^2y^2+H^2}=\lambda/2$; the second derivative at $0$ is $2\lambda-\lambda^2/H$ (or $E_-$ grows like $y^4$ when $2H=\lambda$), which settles the classification, and direct evaluation gives the barrier and the gap. Item 3 follows by diagonalizing with a rotation of angle $\phi$, $\tan 2\phi=2H_{ab}/(H_{aa}-H_{bb})$, so that $\mu_{12}=\tfrac12(\mu_b-\mu_a)\sin 2\phi$. The numerical working formula additionally needs the relation between integrated molar absorptivity and transition dipole and the Gaussian band integral, which are prerequisites outside the two-state algebra.

## Sources

- [N. S. Hush, Intervalence-transfer absorption. Part 2. Theoretical considerations and spectroscopic data, Prog. Inorg. Chem. 8 (1967) 391–444](https://doi.org/10.1002/9780470166093.ch7)
- [M. B. Robin and P. Day, Mixed valence chemistry—a survey and classification, Adv. Inorg. Chem. Radiochem. 10 (1968) 247–422](https://doi.org/10.1016/s0065-2792%2808%2960179-x)
