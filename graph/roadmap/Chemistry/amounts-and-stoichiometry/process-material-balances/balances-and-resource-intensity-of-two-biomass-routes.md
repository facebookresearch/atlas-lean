# Balances and resource intensity of two biomass separation routes

In a stipulated model, routes A and B completely separate a dry feed into a main product $P$ and a coproduct $C$ without reaction or loss. The feed contains equal masses of the two components. Let the feed rates $u,v$ of A and B be nonnegative real numbers in kg/h with $u+v=2$. A route at rate zero carries no material and has no feed composition. Each component has a fixed positive molar mass in kg/mol.

Use a fixed control volume with two feed ports, one per route, and two pure outlet ports, one per product. There is no accumulation or moving boundary. The component specific enthalpies $h_P,h_C$ in MJ/kg are arbitrary real numbers, unchanged by separation, and the enthalpy of mixing is zero. The net transport of kinetic and potential energy is zero. Route A receives $u$ MJ/h of heat and route B receives $v$ MJ/h of shaft work. The combined process rejects $u+v$ MJ/h of heat.

Charge one burden unit per kg of feed. For one common real $c\in[0,1]$, charge $c$ units per MJ of heat supplied and $1-c$ units per MJ of work supplied, with no credit for rejected heat. Stipulate allocation in proportion to the two output masses. Intensity means the burden assigned to $P$ per kg of $P$.

For every such choice there are nonnegative species streams and positive-density energy ports with these data satisfying both the aggregate species balance with zero generation and the steady open first law. Each product has rate $(u+v)/2=1$ kg/h. Net heat into the volume and shaft power out of it are both $-v$ MJ/h. The total hourly burden $B$ and the main-product intensity $I$ satisfy

$$
B=(1+c)u+(2-c)v,\qquad I=B/2.
$$

The intensities at $(u,v)=(2,0)$ and $(0,2)$ are $1+c$ and $2-c$, respectively. These statements concern the stipulated account only, not measured yields, equipment feasibility or a life-cycle assessment.

## Depends on

- [Process stream with nonnegative species flow rates](../process-streams-amount-flow-rates-and-compositio/stream-flow.md)
- [Mass-flow rates of a stream from molar masses](../process-streams-amount-flow-rates-and-compositio/mass-flow.md)
- [Mass composition, defined for positive molar masses and total flow](../process-streams-amount-flow-rates-and-compositio/mass-composition.md)
- [Species balance: inflow minus outflow plus generation is accumulation](../process-streams-amount-flow-rates-and-compositio/is-balance.md)
- [Open first law with kinetic and potential energy](../../../Physics/thermodynamics-and-heat-transfer/thermodynamic-systems-and-cycles/open-first-law-with-kinetic-and-potential-energy.md)
- [Sharing a process between products](industrial-ecology/shared-process-allocation.md)

## Proof depends on

- [Sum over the indices zero and one](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-univ-two.md)
- [Mass composition is mass fractions for positive masses and total flow](../process-streams-amount-flow-rates-and-compositio/mass-composition-eq-mass-fraction.md)
- `ControlVolumes.portEnergyRate_eq_massFlow` and `ProcessPorts.workOut`

## Expansion

Missing results: a simultaneous realization of the material and energy balances and the allocated intensity formula for the two routes.

## Sources

- The result is derived here. The linked stream, first-law and allocation pages supply the definitions and sign conventions. The numerical inputs and the choice of mass allocation are stipulations.
- ISO 14044:2006, *Environmental management: Life cycle assessment: Requirements and guidelines*, Section 4.3.4 (allocation) (not read; unverified).
