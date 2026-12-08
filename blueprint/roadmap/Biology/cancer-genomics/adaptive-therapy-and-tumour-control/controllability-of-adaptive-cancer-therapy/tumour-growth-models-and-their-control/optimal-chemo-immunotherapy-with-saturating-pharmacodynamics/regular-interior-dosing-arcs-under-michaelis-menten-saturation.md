# Regular interior dosing arcs under Michaelis–Menten saturation

In the chemo-immunotherapy model of [Three-regime optimal dosing under Michaelis–Menten saturation in chemo-immunotherapy](three-regime-optimal-dosing-under-michaelis-menten-saturation.md), with exposure weights $A, B > 0$, on any interval where an optimal control lies strictly inside its bounds, its switching potential is negative and the strict Legendre condition holds, so that the interval is a regular interior arc, not a singular one, along which $u^*(t) = -1 + \sqrt{-\Phi_u(t)/A}$ (respectively $v^*(t) = -1 + \sqrt{-\Phi_v(t)/B}$). So saturating pharmacodynamics with only a linear dose penalty already produces regular, continuously modulated dosing arcs.

## Remarks

The source: "on any interval where an optimal control lies strictly inside its bounds, the stationarity condition together with (5) implies that the corresponding switching potential must be negative whenever the associated exposure weight is positive. Consequently, interior segments satisfy the strict Legendre condition and therefore correspond to regular interior arcs rather than singular-control phenomena", and "continuously modulated dosing arises as a first-order PMP consequence of saturation–regularization interaction, without introducing quadratic smoothing terms or invoking singular-control phenomena" (Section 3).

## Depends on

- [Three-regime optimal dosing under Michaelis–Menten saturation in chemo-immunotherapy](three-regime-optimal-dosing-under-michaelis-menten-saturation.md)

## Sources

- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo–immunotherapy scheduling: A hybrid QPSO–SQP approach with Michaelis–Menten pharmacodynamics", Discrete and Continuous Dynamical Systems - B 38 (2026), 280–302, <https://doi.org/10.3934/dcdsb.2026072>. Published version of arXiv:2609.11213, cited next; locators there refer to the arXiv version.
- Bereket Sitotaw Kidane, Md Samiul Haque Motayed, Shuo Wang, "Optimal chemo-immunotherapy scheduling: A hybrid QPSO-SQP approach with Michaelis-Menten pharmacodynamics", arXiv (2026). Section 3 ("Implications for optimal-control structure" and "Structural contrast: control-affine vs. saturating pharmacodynamics"). <https://doi.org/10.48550/arXiv.2609.11213>
