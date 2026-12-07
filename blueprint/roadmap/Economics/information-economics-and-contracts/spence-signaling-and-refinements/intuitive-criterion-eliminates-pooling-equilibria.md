# The Intuitive Criterion eliminates all pooling equilibria in Spence signaling

Under strict single-crossing in the two-type Spence signaling game, no pooling perfect Bayesian equilibrium survives the Cho–Kreps Intuitive Criterion, because the high type can always separate via a deviation that is strictly unprofitable for the low type even at the highest wage.

Consider a two-type [Spence job-market signaling game](spence-job-market-signaling-game.md) with $\theta_L < \theta_H$, prior $p \in (0, 1)$, and strict single-crossing $c_e(e, \theta_H) < c_e(e, \theta_L)$ for all $e > 0$.

**Theorem (Mas-Colell–Whinston–Green Section 13.C).** No pooling equilibrium from the [separating-and-pooling characterization](separating-and-pooling-equilibria-in-spence-signaling.md) at any $e_p \in [0, \hat{e}_p]$ satisfies the [Cho–Kreps Intuitive Criterion](cho-kreps-intuitive-criterion.md).

**Proof sketch.** At a pooling PBE with $e_p \in [0, \hat{e}_p]$ and wage $\bar{\theta} = p \theta_H + (1 - p) \theta_L < \theta_H$, let $e_1 > e_p$ be the unique signal where type $\theta_L$ is indifferent between $(e_p, \bar{\theta})$ and $(e_1, \theta_H)$:

$$
c(e_1, \theta_L) - c(e_p, \theta_L) = \theta_H - \bar{\theta} > 0.
$$

Strict single-crossing integrated over $[e_p, e_1]$ gives

$$
c(e_1, \theta_H) - c(e_p, \theta_H) < c(e_1, \theta_L) - c(e_p, \theta_L) = \theta_H - \bar{\theta}.
$$

By continuity of $c(\cdot, \theta_H)$, there exists $e' > e_1$ close enough to $e_1$ that $c(e', \theta_L) - c(e_p, \theta_L) > \theta_H - \bar{\theta}$ (so $\theta_L \in J(e')$) while $c(e', \theta_H) - c(e_p, \theta_H) < \theta_H - \bar{\theta}$ (so $\theta_H \notin J(e')$ strictly prefers $(e', \theta_H)$ to pooling). Since $\Theta \setminus J(e') = \{\theta_H\}$ forces $w(e') = \theta_H$, the pooling PBE fails the Intuitive Criterion.

## Depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)
- [Separating and pooling equilibria in the Spence signaling game](separating-and-pooling-equilibria-in-spence-signaling.md)
- [Cho–Kreps Intuitive Criterion for signaling games](cho-kreps-intuitive-criterion.md)

## Proof depends on

- [Separating and pooling equilibria in the Spence signaling game](separating-and-pooling-equilibria-in-spence-signaling.md)
- [Cho–Kreps Intuitive Criterion for signaling games](cho-kreps-intuitive-criterion.md)

## Sources

- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C (pp. 458–460, unproductive-education two-type Spence model).
- Joel Sobel, "Signaling Games", *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [doi:10.1007/978-0-387-30440-3_481](https://doi.org/10.1007/978-0-387-30440-3_481), Section 6.2 (pp. 8131–8133, Intuitive Criterion and elimination of pooling in standard signaling games).
- In-Koo Cho and David M. Kreps, "Signaling Games and Stable Equilibria", *The Quarterly Journal of Economics* 102(2):179–221, 1987, [doi:10.2307/1885060](https://doi.org/10.2307/1885060), Section IV.3 (p. 202, Intuitive Criterion) and Section V (pp. 208–214, parallel argument in the related productive-education model).
