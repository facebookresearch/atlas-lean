# Optimal vaccination in multi-region discrete SIR

- [Compartment sizes of one region](sir.md)
- [Parameters of the multi-region SIR model](params.md)
- [Standard-incidence force of infection](force.md)
- [One step of the multi-region model with vaccination](step.md)
- [Trajectory of the multi-region model](trajectory.md)
- [Each region's population is constant](total-trajectory.md)

## The control problem of one region

- [One step of region `j` driven by the other regions](regional-step.md)
- [Region `j`'s component of the full step](step-apply.md)
- [Own infectives in the force of infection](force-update.md)
- [Trajectory of region `j` driven by the other regions](regional-trajectory.md)
- [The full model, read in one region](trajectory-apply-eq-regional-trajectory.md)
- [Weights of the objective functional](weights.md)
- [Running cost](running-cost.md)
- [Terminal cost](terminal-cost.md)
- [Objective functional of region `j`](cost.md)
- [Admissible vaccination sequences](admissible.md)
- [Hamiltonian of region `j`](hamiltonian.md)
- [One backward step of the costates](adjoint-step.md)
- [Terminal costates](terminal-costate.md)
- [Cost to go](cost-to-go.md)
- [Costates along a trajectory segment](costate-from.md)
- [Costates of region `j`](costate.md)
- [Transversality](costate-self.md)
- [Backward recursion of the costates](costate-eq-adjoint-step.md)

## Partial derivatives of the Hamiltonian

- [The costate equation for `S`](has-deriv-at-hamiltonian-s.md)
- [The costate equation for `I`](has-deriv-at-hamiltonian-i.md)
- [The costate equation for `R`](has-deriv-at-hamiltonian-r.md)
- [Derivative of the Hamiltonian in the control](has-deriv-at-hamiltonian-control.md)

## The gradient of the cost

- [The gradient of the cost is the control derivative of the Hamiltonian](has-deriv-at-cost-update.md)

## Existence and the necessary conditions

- [Optimal vaccination is the projected stationary point](eq-min-max-of-is-min-on-cost.md)
- [Existence of an optimal vaccination](exists-is-min-on-cost.md)
- [Discrete Pontryagin conditions for regional vaccination](exists-costate-of-is-min-on-cost.md)

## The multi-region model when region `j` does not infect the other regions

- [Cost of region `j` in the multi-region model](full-cost.md)
- [The other regions do not see region `j`'s vaccination](trajectory-update-of-ne.md)
- [Region `j`'s cost when it does not infect the other regions](full-cost-eq-cost.md)
- [Discrete Pontryagin conditions in the multi-region model](eq-min-max-of-is-min-on-full-cost.md)
- [Existence of an optimal vaccination in the multi-region model](exists-is-min-on-full-cost.md)
