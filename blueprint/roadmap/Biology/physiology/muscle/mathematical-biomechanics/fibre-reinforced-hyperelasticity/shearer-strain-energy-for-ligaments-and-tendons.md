# Shearer strain energy for ligaments and tendons

Shearer's strain energy models an incompressible ligament or tendon whose fascicles contain crimped collagen fibrils. The
crimp angle grows from zero on the fascicle axis to an outer value $\theta_o$, here with $0 < \theta_o < \pi/2$, the range in
which the formulas below are defined. Fibrils straighten progressively as the fascicle is stretched, and all are taut
once the fibre stretch reaches $1/\cos\theta_o$.

Write the energy in terms of the [strain invariants](strain-invariants-of-a-fibre-reinforced-solid.md) $I_1$ and $I_4$:

$$W(I_1, I_4) = (1 - \phi) \frac{\mu}{2} (I_1 - 3) + \phi \, W_f(I_4),$$

where:

- $\phi$ is the volume fraction of fascicles;
- $\mu > 0$ is the shear modulus of the neo-Hookean matrix;
- $E$ is the Young's modulus of the fibrils.

The fibre energy is

$$W_f(I_4) = \begin{cases} 0, & I_4 < 1, \\ \dfrac{E}{6 \sin^2 \theta_o} \Bigl( 4 \sqrt{I_4} - 3 \log I_4 - \dfrac{1}{I_4} - 3 \Bigr), & 1 \le I_4 \le \dfrac{1}{\cos^2 \theta_o}, \\ E \Bigl( \beta \sqrt{I_4} - \dfrac{1}{2} \log I_4 + \eta \Bigr), & I_4 > \dfrac{1}{\cos^2 \theta_o}, \end{cases}$$

with

$$\beta = \frac{2 (1 - \cos^3 \theta_o)}{3 \sin^2 \theta_o}, \qquad \eta = -\frac{1}{2} - \frac{\cos^2 \theta_o}{\sin^2 \theta_o} \log \frac{1}{\cos \theta_o} .$$

The integration constants are fixed by $W_f = 0$ at $I_4 = 1$ and by continuity of $W_f$ at $I_4 = 1/\cos^2 \theta_o$. With
$\lambda = \sqrt{I_4}$, the fibre traction $2 I_4 W_f'(I_4)$ equals

- $\frac{E}{3 \sin^2 \theta_o} \bigl( 2\lambda - 3 + \lambda^{-2} \bigr)$ in the toe region $1 \le \lambda \le 1/\cos\theta_o$;
- $E (\beta \lambda - 1)$ beyond it.

This is the average traction of a fascicle whose crimp angle at normalized radius $\rho$ is
$\sin^{-1}(\sin\theta_o \, \rho)$.

## Depends on

- [Strain invariants of a fibre-reinforced solid](strain-invariants-of-a-fibre-reinforced-solid.md), for $I_1$ and $I_4$

## Proof depends on

## Sources

- T. Shearer, "A new strain energy function for the hyperelastic modelling of ligaments and tendons based on fascicle microstructure", *Journal of Biomechanics* 48 (2015), 290–297, <https://doi.org/10.1016/j.jbiomech.2014.11.031>. Read in the published open-access (CC BY) article, rendered as page images (journal pages 293–295):
    - Section 2, the crimp distribution (32) and the tractions (33), (35)–(37);
    - Section 3, equations (38)–(55), including the integration constants (51) and the matrix energy (52).

    The source writes the range of (45) as $0 \le I_4 \le 1/\cos^2\theta_o$. That conflicts with its own (43), stated for $\lambda \ge 1$, and with (47) and (49); this page uses $1 \le I_4$, as those passages do. The constant $\eta$ is the one printed in (51), and it agrees with the continuity condition the source imposes. The source requires $\mu > 0$ and does not state signs for $\phi$ or $E$.
