# Gillespie propensities and the mass-action Markov chain of a reaction network

Holding and jump times of the stochastic semantics of chemical reaction networks are separate definitions and are not part
of this node; nor are the reaction network, the mass-action propensity with falling factorials and the state after a firing,
which have their own pages. This node collects the remaining model clauses.

Let the species set $S$ and the reaction set be finite. For reaction $r$, write $a_r,b_r\in\mathbb{N}^S$
for the reactant and product vectors. The rate constants $k_r>0$ include any fixed volume factors.
A null reaction ($a_r=b_r$), if retained, counts as a firing but not as a change of state.

## Expansion

- **Gillespie propensity.** The rate $\alpha_r(x)=c_r\prod_{s\in S}\binom{x_s}{a_{r,s}}$ in state
  $x\in\mathbb{N}^S$, with rate $c_r>0$ per distinct combination of reactant molecules.
- **Conversion of rate constants.** Equality with the falling-factorial propensity for
  $k_r=c_r/\prod_{s\in S}a_{r,s}!$.
- **Compatibility up to explosion.** From each initial state, equality in law of the network's state path
  and the minimal continuous-time Markov chain on $\mathbb{N}^S$ with rate
  $\sum_{r:\,a_r\le x,\ x-a_r+b_r=y}\alpha_r(x)$ from $x$ to $y\ne x$.

## Depends on

- [Stochastic mass-action network](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/mass-action.md): nonnegative falling-factorial rates that vanish when reactants are missing.
- [Jump kernel](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/jump-pmf.md): probabilities grouped by successor state.
- [Driving steps](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/input-measure-2.md): independent random maps and rate-one exponential clocks.
- [Holding rate](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/hold-rate.md): total propensity when positive, otherwise rate one for fictitious self-jumps.
- [Holding times](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/holding-time.md): clocks divided by the holding rates.
- [Network jump times](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/jump-time-2.md): cumulative holding times.
- [Network path](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/path-2.md): the state between successive jump times.
- [Minimal chain construction](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md): the countable-state chain with an infinite hold at zero exit rate.
- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [Stochastic mass-action propensity](../stochastic-mass-action-metabolic-control-and-flu/propensity.md)
- [State after one reaction firing](../stochastic-mass-action-metabolic-control-and-flu/fire.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md): unordered choices of reactants of each species.
- [Falling factorial count for embeddings](../../../Combinatorics/elementary-enumeration/counting-injections-between-finite-types/falling-factorial-count-for-embeddings.md): ordered choices without replacement for each species.
- [Rate-weighted jump kernel](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/of-real-hold-rate-mul-jump-pmf.md): off-diagonal rates as sums over reactions with the same successor.

## Related topics

- [Generator of the mass-action chain on a finite state class](../stochastic-mass-action-metabolic-control-and-flu/class-generator.md)

## Sources

- Exact Stochastic Simulation of Coupled Chemical Reactions — D. T. Gillespie, J. Phys. Chem. 81(25):2340-2361, 1977, Sec. IIIA, eq. (15). <https://www.cl.cam.ac.uk/teaching/2425/Bioinfo/papers/DanielGillespie1.pdf>
- Programmability of Chemical Reaction Networks — M. Cook, D. Soloveichik, E. Winfree, J. Bruck, Sec. 2.1, eqs. (1) and (2) (falling-factorial rates with volume; continuous-time Markov process). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
