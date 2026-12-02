# Moment equations of the Huxley crossbridge model

In Huxley's crossbridge model with first-order kinetics, $n(x, t)$ is the fraction of attached crossbridges with
displacement $x \in \mathbb{R}$ at time $t$. Given a shortening velocity $v(t)$, a binding rate $f(x) \ge 0$ and an
unbinding rate $g(x) \ge 0$, it obeys

$$\frac{\partial n}{\partial t} - v(t) \frac{\partial n}{\partial x} = f(x) - \bigl[ f(x) + g(x) \bigr] n .$$

Its raw moments are $M_\lambda(t) = \int_{-\infty}^{\infty} x^\lambda n(x, t) \, dx$, for $\lambda = 0, 1, 2, \dots$. Write
$b_\lambda = \int_{-\infty}^{\infty} x^\lambda f(x) \, dx$.

Suppose that, for the $\lambda$ considered:

- $b_\lambda$ and the moments are finite;
- the equation may be multiplied by $x^\lambda$ and integrated term by term, with the time derivative taken outside the
    integral;
- the boundary terms $x^\lambda n(x, t)$ vanish as $|x| \to \infty$.

Then

$$M_\lambda'(t) + v(t) \, \lambda \, M_{\lambda - 1}(t) = b_\lambda - \int_{-\infty}^{\infty} x^\lambda \bigl[ f(x) + g(x) \bigr] n(x, t) \, dx ,$$

where for $\lambda = 0$ the term $\lambda M_{\lambda - 1}$ is read as $0$.

No approximation is made in deriving these equations. To evaluate the integral on the right-hand side, a
distribution-moment approximation makes an assumption about the form of $n(x, t)$. The force is proportional to $M_1$
and the stiffness to $M_0$.

## Depends on

## Proof depends on

## Sources

- G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories of muscular contraction", *Mathematical Biosciences* 329 (2020), 108455, <https://doi.org/10.1016/j.mbs.2020.108455>, p. 2: Section 2.1, equation (1) and the remark that force and stiffness are proportional to the first and zeroth moments; Section 2.2, equations (2)–(4), with the remarks that no approximation has been made at that point and that evaluating the integral requires an assumption about the form of $n$.

    The source obtains (4) by integrating by parts; the finiteness, interchange and decay hypotheses above are this page's.
