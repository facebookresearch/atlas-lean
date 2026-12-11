
# Matching equilibria are equilibria of a Bayesian game

In the [marriage market with noisy signals](marriage-market-with-noisy-signals.md), consider the two-player game of incomplete information in which player 1 has a type $y$ with density $g$ and chooses a threshold $\hat\theta \in [\underline\theta, \bar\theta]$, and player 2 has an independent type $x$ with density $f$ and chooses $\hat\omega \in [\underline\omega, \bar\omega]$, with payoffs

$$U_1(\hat\theta \mid y, \hat\omega(\cdot)) = \frac{\int_{\hat\theta}^{\bar\theta} a(\theta, y)\, \gamma(\theta, y)\, m(\theta)\, d\theta}{\delta + \int_{\hat\theta}^{\bar\theta} a(\theta, y)\, m(\theta)\, d\theta}, \qquad U_2(\hat\omega \mid x, \hat\theta(\cdot)) = \frac{\int_{\hat\omega}^{\bar\omega} b(\omega, x)\, \alpha(\omega, x)\, n(\omega)\, d\omega}{\delta + \int_{\hat\omega}^{\bar\omega} b(\omega, x)\, n(\omega)\, d\omega},$$

where $\delta = (1 - \beta)/\beta$, $a$ and $\gamma$ are computed with the acceptance sets $\Lambda_x = [\hat\omega(x), \bar\omega]$, and $b$ and $\alpha$ with $\Xi_y = [\hat\theta(y), \bar\theta]$. A pair of threshold functions $(\hat\theta^*(y), \hat\omega^*(x))$ is a matching equilibrium in reservation-signal strategies if and only if it is a pure strategy equilibrium of this game, that is, $\hat\theta^*(y)$ maximizes $U_1(\cdot \mid y, \hat\omega^*(\cdot))$ for almost every $y$ and $\hat\omega^*(x)$ maximizes $U_2(\cdot \mid x, \hat\theta^*(\cdot))$ for almost every $x$.

## Depends on

- [Marriage market with noisy signals](marriage-market-with-noisy-signals.md)

## Proof depends on

- [Optimal acceptance follows a reservation signal](optimal-acceptance-follows-a-reservation-signal.md): a proof prerequisite.

The proof is not yet broken down into graph pages; see Expansion.

## Expansion

The proof is not yet broken down into graph pages; it needs:

- for a reservation-signal strategy with threshold $\hat\theta$, the value function takes the form $a\gamma + (1 - a)\beta\Psi$ above $\hat\theta$ and $\beta\Psi$ below it, and integrating against $m(\theta)$ gives $\beta\Psi(y) = U_1(\hat\theta \mid y, \hat\omega(\cdot))$ (the source's (4)), and symmetrically for women (the source's (6)) (proof obligation);
- when both sides accept with positive probability, the optimal reservation-signal strategy maximizes the value, so the equilibrium conditions coincide with the maximization of $U_1$ and $U_2$; the case in which everyone rejects is checked directly (proof obligation).

## Sources
- H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory* 129(1):81–113, 2006, <https://doi.org/10.1016/j.jet.2005.01.008> (version read: the typeset journal article): Section 3.1, (4) and (6), and Section 3.2, the game with payoffs (7) and (8), problems (9) and (10), and Proposition 2 with its proof (pp. 88–91).
