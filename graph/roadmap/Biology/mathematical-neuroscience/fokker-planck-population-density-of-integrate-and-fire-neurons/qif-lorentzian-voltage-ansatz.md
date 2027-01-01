# Lorentzian ansatz for conditional voltage densities

In quadratic integrate-and-fire voltage transport, the Lorentzian ansatz prescribes the conditional voltage density at each real excitability $\eta$ and each time $t$ in the model's time interval by

$$\rho(V\mid\eta,t)=\frac{x(\eta,t)}{\pi\bigl((V-y(\eta,t))^2+x(\eta,t)^2\bigr)},\qquad V\in\mathbb R.$$

Here $x(\eta,t)>0$ is the half-width at half maximum, $y(\eta,t)\in\mathbb R$ is the centre, and $w(\eta,t)=x(\eta,t)+iy(\eta,t)$, where $i^2=-1$, records both parameters.

## Depends on

- [Fast-synapse quadratic integrate-and-fire voltage transport](fast-synapse-qif-voltage-transport.md)

## Proof depends on

None.

## Sources

- E. Montbrió, D. Pazó and A. Roxin, Macroscopic description for networks of spiking neurons, Phys. Rev. X 5 (2015), 021028, arXiv:1506.06581v1, Section II, equation (5), and Section II B, notation following equation (10).
