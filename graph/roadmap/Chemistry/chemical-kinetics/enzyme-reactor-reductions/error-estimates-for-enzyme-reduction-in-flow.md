# Error estimates for quasi-steady enzyme kinetics in flow

The task is to bound the error of a quasi-steady reduction in a reactor with inflow and outflow. For the tube model, compare the transported substrate and complex with their formal outer profiles at a downstream cross-section. Distinguish the inlet layer from the front where the incoming fluid first arrives.

## Depends on

- [Enzyme transport in a tube without diffusion](enzyme-transport-in-a-tube-without-diffusion.md)
- [Outer quasi-steady transport law for the substrate](outer-quasi-steady-transport-law.md)
- [Complex profile in the enzyme inlet layer](complex-profile-in-the-inlet-layer.md)

## Proof depends on

- [Substrate balance along tube characteristics](substrate-balance-along-tube-characteristics.md): track the total carried by a fluid element.
- [Implicit substrate law behind the inlet front](implicit-substrate-law-behind-the-inlet-front.md): identify the reduced substrate on a positive incoming characteristic.

## Expansion

Specify the inlet regularity, parameter family as $\varepsilon=E_0/S_0$ tends to zero, error norm and observation window. State how far the comparison stays from $y=t$ and from the inlet, or include the necessary layer corrections. Supply a checked estimate with its constants and parameter range. A finite reactor with a separate outlet condition requires its own model and justification.

## Sources

- A. C. Fowler, [*Convective Diffusion of an Enzyme Reaction*](https://people.maths.ox.ac.uk/fowler/papers/1977.1.pdf#page=4), *SIAM Journal on Applied Mathematics* 33 (1977), no. 2, 289–297, §3, pp. 292–293, (20)–(31), for the tube model and formal profiles only.
- Background: L. A. Segel and M. Slemrod, [*The Quasi-Steady-State Assumption: A Case Study in Perturbation*](https://doi.org/10.1137/1031091), *SIAM Review* 31 (1989), no. 3, pp. 446–477 (not read; unverified).
