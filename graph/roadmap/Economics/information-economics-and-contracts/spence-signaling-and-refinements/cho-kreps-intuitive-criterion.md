# Cho–Kreps Intuitive Criterion for signaling games

The Cho–Kreps Intuitive Criterion refines perfect Bayesian equilibrium in the two-type Spence signaling game by rejecting an equilibrium whenever some off-path signal leaves at least one non-equilibrium-dominated type and some surviving type strictly gains under every competitive wage supported on the surviving types.

Let $(e^*, w^*, \mu)$ be a [perfect Bayesian equilibrium](perfect-bayesian-equilibrium-of-signaling-game.md) of a two-type [Spence job-market signaling game](spence-job-market-signaling-game.md) with type space $\Theta = \{\theta_L, \theta_H\}$ and equilibrium payoffs $u^*(\theta) = w^*(e^*(\theta)) - c(e^*(\theta), \theta)$ for $\theta \in \Theta$. Because competitive wages induced by any belief $\nu \in \Delta(\Theta)$ lie in $[\theta_L, \theta_H]$ with upper bound $\theta_H$, for any off-path education signal $e' \notin \{e^*(\theta_L), e^*(\theta_H)\}$ define the set of **equilibrium-dominated** types:

$$
J(e') = \bigl\{ \theta \in \Theta : u^*(\theta) > \theta_H - c(e', \theta) \bigr\}.
$$

The equilibrium $(e^*, w^*, \mu)$ **fails the Cho–Kreps Intuitive Criterion** if there exist an off-path signal $e' \in E$ with $J(e') \neq \Theta$ and a surviving type $\theta' \in \Theta \setminus J(e')$ such that

$$
u^*(\theta') < \min_{\theta \in \Theta \setminus J(e')} \theta - c(e', \theta'),
$$

meaning that $\theta'$ strictly prefers $e'$ under every competitive wage supported on the surviving types $\Theta \setminus J(e')$. The equilibrium **satisfies the Intuitive Criterion** if no such pair $(e', \theta')$ exists.

## Depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)
- [Perfect Bayesian equilibrium of the two-type Spence signaling game](perfect-bayesian-equilibrium-of-signaling-game.md)

## Proof depends on

None.

## Sources

- In-Koo Cho and David M. Kreps, "Signaling Games and Stable Equilibria", *The Quarterly Journal of Economics* 102(2):179–221, 1987, [doi:10.2307/1885060](https://doi.org/10.2307/1885060), Section IV.3 (Definition of the Intuitive Criterion, p. 202).
- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C and Appendix 13.A (pp. 458–460, 471–473).
