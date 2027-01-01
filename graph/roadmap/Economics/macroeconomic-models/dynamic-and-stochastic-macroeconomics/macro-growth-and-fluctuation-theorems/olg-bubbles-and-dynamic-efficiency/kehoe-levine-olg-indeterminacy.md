# Kehoe-Levine indeterminacy in OLG

Generic economies with finitely many infinitely lived consumers have locally unique equilibria, and finitely many if the set of equilibria is compact, whereas multigood overlapping-generations economies can have continua of perfect-foresight equilibria near a steady state, counted by stable roots minus initial conditions.

**Setting.** (a) An exchange economy with $m$ infinitely lived consumers, $\ell$ goods per date, smooth, strictly increasing, strictly concave, additively separable discounted utilities and bounded endowments bounded away from zero. (b) A stationary [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md) with $\ell$ goods, two-period lives and smooth demands, whose perfect-foresight equilibria satisfy the second-order system $x(p_{t-1},p_t)+y(p_t,p_{t+1})=0$ with old and young excess demands $x,y$. Normalize prices to remove common scale and assume the normalized dynamics define a smooth local map with a hyperbolic stationary point. Let $s$ be the stable dimension. For the dimension claim assume an intersection with the initial-date restrictions and assume the restriction map has full row rank when restricted to the local stable manifold at that intersection; the dimension is $s$ minus that rank.

**Theorem (Kehoe and Levine 1985).**

1. In the finite-agent case, the source's regular-economy result gives generic local determinacy. Specify the admissible endowment perturbation space and notion of genericity before asserting generic finiteness or a full-measure statement. If, for the economies in a generic set, every equilibrium is regular and the set of normalized equilibria is compact, then their number is finite: each equilibrium is isolated, and a compact discrete set is finite.
2. In (b), the perfect-foresight equilibria converging to the steady state form, near it, a manifold whose dimension is $s$ minus the number of independent conditions fixed at the initial date (one per good, adjusted for price normalization and, at a monetary steady state, for the initial nominal money stock); this dimension is positive for open sets of economies, so indeterminacy is robust.

## Expansion

- In (a), equilibria correspond to welfare weights in the $(m-1)$-simplex solving $m-1$ transfer equations, so transversality gives generic local uniqueness. The solutions form a compact set if the transfers depend continuously on the weights up to the boundary of the simplex, because a consumer with the weight $0$ consumes nothing and cannot satisfy its transfer equation. Then generic finiteness follows.
- In (b), linearize the system and use the stable manifold theorem: converging paths are parametrized by the stable subspace of dimension $s$.
- Impose the initial-date market clearing and normalizations; open sets of economies with $s$ exceeding their number exist by explicit examples.

## Depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Proof depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)
- [Linear rational expectations difference system](../../new-keynesian-dsge-and-determinacy/linear-rational-expectations-system.md)

## Sources

- [Kehoe and Levine (1985), Comparative Statics and Perfect Foresight in Infinite Horizon Economies, Econometrica 53(2), 433-453](https://doi.org/10.2307/1911244)
