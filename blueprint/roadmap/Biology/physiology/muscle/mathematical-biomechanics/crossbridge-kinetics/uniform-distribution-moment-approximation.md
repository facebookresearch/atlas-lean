# Uniform distribution-moment approximation

A **distribution-moment approximation** closes the
[moment equations of the Huxley crossbridge model](moment-equations-of-the-huxley-crossbridge-model.md) by assuming a form
for the bond distribution in terms of its first moments. In the **uniform** approximation, $n(\cdot, t)$ is taken to be
uniform with the same first three moments. With $M_0 > 0$ and $M_0 M_2 > M_1^2$, set

$$x_0 = \frac{M_1}{M_0}, \qquad \Delta = \frac{\sqrt{3}}{M_0} \sqrt{M_0 M_2 - M_1^2}, \qquad n(x, t) = \begin{cases} \dfrac{M_0^2}{2 \sqrt{3} \sqrt{M_0 M_2 - M_1^2}}, & x \in [x_0 - \Delta, x_0 + \Delta], \\ 0, & \text{otherwise}, \end{cases}$$

so that $\int x^\lambda n \, dx = M_\lambda$ for $\lambda = 0, 1, 2$.

Let $\tilde\phi_\lambda(M_0, M_1, M_2)$ be the value of $\int x^\lambda [f + g] n \, dx$ for this $n$. Assume that $f$ and $g$ are
piecewise polynomial, with finitely many pieces. Then $\tilde\phi_\lambda$ is an explicit combination of the partial moments

$$\int_{c_1}^{c_2} x^\lambda n \, dx = \frac{1}{\lambda + 1} \, \frac{M_0^2}{2 \sqrt{3} \sqrt{M_0 M_2 - M_1^2}} \Bigl[ x^{\lambda + 1} \Bigr]_{x = \min(\max(x_0 - \Delta, c_1), x_0 + \Delta)}^{\max(\min(x_0 + \Delta, c_2), x_0 - \Delta)} .$$

The approximation is the closed system of three ordinary differential equations

$$M_0' = b_0 - \tilde\phi_0, \qquad M_1' + v(t) M_0 = b_1 - \tilde\phi_1, \qquad M_2' + 2 v(t) M_1 = b_2 - \tilde\phi_2 .$$

Zahalak's original approximation is the same construction with a Gaussian in place of the uniform distribution.

## Depends on

- [Moment equations of the Huxley crossbridge model](moment-equations-of-the-huxley-crossbridge-model.md), for the moment equations and the constants $b_\lambda$

## Proof depends on

## Sources

- G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories of muscular contraction", *Mathematical Biosciences* 329 (2020), 108455, <https://doi.org/10.1016/j.mbs.2020.108455>. Read in the published article PDF on the author's website, rendered as page images (pages 2–4):
    - Section 2.2.1, the Gaussian approximation and the expression of the integral in partial moments;
    - Section 2.2.3, the uniform form (19), the partial moments (20)–(21), and the closed system at the end of that section.

    The conditions $M_0 > 0$ and $M_0 M_2 > M_1^2$ are the ones under which the source's formula (19) is defined; the source does not state them separately. The source works with piecewise-polynomial rates throughout (Section 2.2), and this page makes that setting an explicit hypothesis. The source's numerical comparison of the approximations is not stated.
