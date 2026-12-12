# Carter-Sandstede fast pulses with oscillatory tails in FitzHugh-Nagumo

Along the fast pulse family of the FitzHugh-Nagumo system, the rest state can change from a saddle to a saddle-focus; through this Belyakov transition there exist fast pulses whose tails oscillate, continuing the classical fast pulses.

Let $u_t = u_{xx} + f(u) - w$, $w_t = \varepsilon(u - \gamma w)$ with $f(u) = u(1 - u)(u - a)$, $\gamma > 0$ and $0 < \varepsilon \ll 1$, and consider the travelling-wave ODE in $\mathbb{R}^3$ along the fast-pulse branch as $a$ decreases toward the regime where the stable eigenvalues of the rest state at the pulse speed collide and become complex.

**Theorem (Carter and Sandstede, 2015).** Under the hypotheses above, for each sufficiently small $\varepsilon > 0$ the fast-pulse branch passes a Belyakov transition at a parameter value $a_B(\varepsilon)$, beyond which the rest state is a saddle-focus, and fast travelling pulses persist on both sides; on the saddle-focus side their tails satisfy

$$
u(\xi) = A e^{-\rho \xi} \cos(\omega \xi + \varphi) + o\big(e^{-\rho\xi}\big) \quad (\xi \to +\infty), \qquad \omega > 0 ,
$$

and these oscillatory-tail pulses lie on the same continuous family as the classical fast pulses, constructed by geometric blow-up of the slow manifold near the transition.

## Depends on

None.

## Proof depends on

- [Existence of travelling pulses for the FitzHugh–Nagumo equations](../../fitzhugh-nagumo-model/travelling-pulses-in-nerve-models/existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Eigenvalue structure of the rest state along the pulse family and the Belyakov transition.
2. Blow-up analysis of the slow manifold near the transition point.
3. Existence and continuation of fast pulses with oscillatory tails.

## Sources

- [P. Carter and B. Sandstede, *Fast pulses with oscillatory tails in the FitzHugh-Nagumo system*, SIAM J. Math. Anal. 47 (2015), 3393-3441](https://doi.org/10.1137/140999177)
