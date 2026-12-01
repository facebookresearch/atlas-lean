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

The moment equations are exact. For general rates they do not close on finitely many moments, because the last
integral can depend on more of the distribution than those moments. They do close for some rates: if $f + g$ is a
constant $c$, the integral is $c M_\lambda$. The force is proportional to $M_1$ and the stiffness to $M_0$.

## Depends on

## Proof depends on

## Sources

- G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories of muscular contraction", *Mathematical Biosciences* 329 (2020), 108455, <https://doi.org/10.1016/j.mbs.2020.108455>. Read in the published article PDF on the author's website, rendered as page images (pages 2–4): Section 2.1, equation (1) and the remark that force and stiffness are proportional to the first and zeroth moments; Section 2.2, equations (2)–(4), with the remark that no approximation has been made at that point.

    The source integrates by parts without stating decay or integrability conditions; this page states them as hypotheses.
