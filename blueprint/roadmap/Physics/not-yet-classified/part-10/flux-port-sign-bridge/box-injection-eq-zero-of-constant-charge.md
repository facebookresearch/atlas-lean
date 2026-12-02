# Steady enclosed charge gives zero injection at the box

For the box `Set.Icc lo hi`, with
terminal outward currents identified with the outward face fluxes of a current density `J`, a
charge density `ρ` whose enclosed charge is constant in time, and the local continuity law
`ρdot + div J = 0` at time `t`: the outflow at the box node is zero, and every nodal injection
compatible with current balance vanishes there. The zero flux balance is derived by
`boxTerminalCurrents_sum_eq_zero_of_constantCharge`, not assumed.
