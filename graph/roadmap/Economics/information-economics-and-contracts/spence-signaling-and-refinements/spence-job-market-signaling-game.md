# Spence job-market signaling game

The Spence job-market signaling game models a privately informed worker who chooses a costly unproductive signal before competitive employers observe the signal and bid wages equal to expected productivity.

A two-type **Spence job-market signaling game** consists of:

- two worker productivity types $\theta_L < \theta_H$ in $(0, \infty)$ with prior probability $p = \mathbb{P}(\theta = \theta_H) \in (0, 1)$ and $1 - p = \mathbb{P}(\theta = \theta_L)$;
- an education signal space $E = [0, \infty)$ and a twice continuously differentiable cost function $c : [0, \infty) \times \{\theta_L, \theta_H\} \to [0, \infty)$ satisfying $c(0, \theta) = 0$, $c_e(e, \theta) > 0$, $c_{ee}(e, \theta) \ge 0$, $\lim_{e \to \infty} c(e, \theta) = \infty$, and the **Spence–Mirrlees strict single-crossing condition**:

    $$
    c_e(e, \theta_H) < c_e(e, \theta_L) \qquad \text{for every } e > 0;
    $$

- a quasilinear worker payoff $U(w, e, \theta) = w - c(e, \theta)$ from wage $w \in \mathbb{R}$ and education $e \ge 0$;
- at least two identical Bertrand-competing employers who observe $e$ (but not $\theta$) and simultaneously offer wages, so equilibrium wage equals posterior expected productivity $w(e) = \mathbb{E}_\mu[\theta \mid e]$.

In Spence's linear-cost specialization $c(e, \theta) = e / \theta$, the marginal cost ratio is $1 / \theta_H < 1 / \theta_L$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C (pp. 450–454).
- Michael Spence, "Job Market Signaling", *The Quarterly Journal of Economics* 87(3):355–374, 1973, [doi:10.2307/1882010](https://doi.org/10.2307/1882010), Section 5 ("Properties of informational equilibria: an example", pp. 361–368, linear-cost example).
- Joel Sobel, "Signaling Games", *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [doi:10.1007/978-0-387-30440-3_481](https://doi.org/10.1007/978-0-387-30440-3_481), "The Basic Model" (pp. 8127–8130, standard signaling game with single crossing).
