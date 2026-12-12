# Cantrell-Cosner dynamics of predator-prey models with Beddington-DeAngelis response

A predator–prey model with Beddington–DeAngelis response is permanent exactly when the predator can invade the prey equilibrium; otherwise the predator dies out.

Let $u' = ru\Bigl(1 - \dfrac{u}{K}\Bigr) - \dfrac{euv}{1 + au + bv}$, $v' = v\Bigl(-d + \dfrac{fu}{1 + au + bv}\Bigr)$ on $\mathbb{R}^2_+$ with $r, K, e, f, d > 0$ and $a, b \ge 0$; $b > 0$ measures predator interference.

**Theorem (Cantrell and Cosner, 2001).** The system is permanent (both species uniformly bounded away from zero for all positive initial data) if and only if the predator can invade the prey-only equilibrium:

$$
\text{permanence} \iff \frac{fK}{1 + aK} > d,
$$

and if $fK/(1 + aK) \le d$ every positive solution converges to $(K, 0)$. Under further explicit conditions (sufficiently strong interference relative to handling) the positive equilibrium is globally asymptotically stable.

## Depends on

None.

## Proof depends on

- [Average Lyapunov function permanence criterion](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/permanence-and-coexistence/average-lyapunov-permanence-criterion.md)
- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The Beddington–DeAngelis functional response and the ODE model.
2. Invasion analysis of the boundary equilibria and permanence via the acyclic boundary flow.
3. Predator extinction below threshold and global stability of the interior equilibrium via Lyapunov functions.

## Sources

- [R. S. Cantrell and C. Cosner, *On the dynamics of predator-prey models with the Beddington-DeAngelis functional response*, J. Math. Anal. Appl. 257 (2001), 206-222](https://doi.org/10.1006/jmaa.2000.7343)
