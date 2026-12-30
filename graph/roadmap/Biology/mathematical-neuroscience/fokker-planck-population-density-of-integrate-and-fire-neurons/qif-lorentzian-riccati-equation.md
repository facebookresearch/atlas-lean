# Complex evolution of a Lorentzian conditional voltage density

Fix a real excitability $\eta$ in fast-synapse quadratic integrate-and-fire voltage transport. Let the Lorentzian ansatz parameters $x(\eta,\cdot)>0$ and $y(\eta,\cdot)$ be continuously differentiable on the model's time interval. The corresponding density satisfies the conditional continuity equation at every real voltage and every time in that interval if and only if its complex parameter $w=x+iy$ satisfies

$$\partial_t w(\eta,t)=i\bigl(\eta+Jr(t)+I(t)-w(\eta,t)^2\bigr).$$

Here $J$, $r$, and $I$ are the coupling strength, population firing rate, and common input of the transport model.

## Depends on

- [Fast-synapse quadratic integrate-and-fire voltage transport](fast-synapse-qif-voltage-transport.md)
- [Lorentzian ansatz for conditional voltage densities](qif-lorentzian-voltage-ansatz.md)

## Proof depends on

None.

## Sources

- E. Montbrió, D. Pazó and A. Roxin, Macroscopic description for networks of spiking neurons, Phys. Rev. X 5 (2015), 021028, arXiv:1506.06581v1, Sections II B and II E, substitution of equation (5) into equation (4), equation (10), and the fast-synapse specialization following equation (10).
