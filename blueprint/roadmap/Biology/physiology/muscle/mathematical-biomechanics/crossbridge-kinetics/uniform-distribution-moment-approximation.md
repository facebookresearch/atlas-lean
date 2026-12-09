# Uniform distribution-moment approximation

A **distribution-moment approximation** closes the
[moment equations of the Huxley crossbridge model](moment-equations-of-the-huxley-crossbridge-model.md) by assuming a form
for the bond distribution in terms of its first moments. In the **uniform** approximation, $n(\cdot, t)$ is taken to be
uniform. With $M_0 > 0$ and $M_0 M_2 > M_1^2$, set

$$x_0 = \frac{M_1}{M_0}, \qquad \Delta = \frac{\sqrt{3}}{M_0} \sqrt{M_0 M_2 - M_1^2}, \qquad n(x, t) = \begin{cases} \dfrac{M_0^2}{2 \sqrt{3} \sqrt{M_0 M_2 - M_1^2}}, & x \in [x_0 - \Delta, x_0 + \Delta], \\ 0, & \text{otherwise}, \end{cases}$$

Let $\tilde\phi_\lambda(M_0, M_1, M_2)$ be the value of $\int x^\lambda [f + g] n \, dx$ for this $n$. Assume that $f$ and $g$ are
piecewise polynomial, with finitely many pieces.
Assume also that $x\mapsto x^k f(x)$ is Lebesgue integrable on $\mathbb R$ for $k=0,1,2$, and write $b_k=\int_{\mathbb R} x^k f(x)\,dx$. Fix an open time domain $I\subseteq\mathbb R$. A triple of real moment trajectories satisfies the approximation exactly when the moment conditions above and the differential equations below hold for every $t\in I$.

The approximation is the closed system of three ordinary differential equations

$$M_0' = b_0 - \tilde\phi_0, \qquad M_1' + v(t) M_0 = b_1 - \tilde\phi_1, \qquad M_2' + 2 v(t) M_1 = b_2 - \tilde\phi_2 .$$

## Remarks

The source's claims beyond the statement above. Donovan (2020, p. 4, immediately after (19)): “for which $\int_{-\infty}^{\infty} x^\lambda n(x,t)\,dx = M_\lambda(t)$ for $\lambda = 0,1,2$.”

## Sources

- G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories of muscular contraction", *Mathematical Biosciences* 329 (2020), 108455, <https://doi.org/10.1016/j.mbs.2020.108455>, pp. 2–4:
    - Section 2.2.1, the Gaussian approximation and the expression of the integral in partial moments;
    - Section 2.2.3, the uniform form (19), the partial moments (20)–(21), and the closed system at the end of that section.

    The conditions $M_0 > 0$ and $M_0 M_2 > M_1^2$ are this page's; the source works with piecewise-polynomial rates (Section 2.2). The source's numerical comparison of the approximations is not stated.
