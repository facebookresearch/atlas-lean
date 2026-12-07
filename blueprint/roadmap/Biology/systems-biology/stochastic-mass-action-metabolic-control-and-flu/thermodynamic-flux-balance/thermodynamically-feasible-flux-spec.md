# Thermodynamically feasible flux for given chemical potentials

For finite species `M`
and reactions `R`, the internal reactions are `I` and the exchange reactions are its complement.
The Gibbs energy is `S.transpose.mulVec μ`, whose coordinates are `∑ m, S m r * μ m`.
An internal reaction with nonzero flux must have strictly negative flux times Gibbs energy;
equivalently, negative energy permits nonnegative flux, positive energy permits nonpositive
flux, and zero energy forces zero flux. Inactive and exchange reactions impose no constraint.
Unqualified feasibility means that some supplied potential vector meets this condition.
Feasibility is invariant under positive scaling of flux and under `μ ↦ λ • μ + η`, with
`λ > 0` and `η` annihilating every internal stoichiometric column.

Potentials have units of energy per amount, stoichiometry has products positive, and flux is
signed relative to the written reaction direction; `μ` is supplied as data.

The cited equations give the direction criterion and reaction energy; they do not prove the two
invariance clauses requested here.

## Sources

- D. De Martino et al., "Counting and correcting thermodynamically infeasible flux cycles in genome-scale metabolic networks", Metabolites 3 (2013), 946–966, Section 1, Equations (1) and (2) and the definition of Ω preceding (2), doi:10.3390/metabo3040946; A. Kümmel, S. Panke and M. Heinemann, "Systematic assignment of thermodynamic constraints in metabolic network models", BMC Bioinformatics 7 (2006), 512, Results, Equation (1), doi:10.1186/1471-2105-7-512.
