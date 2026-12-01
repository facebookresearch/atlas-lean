# Constrained allocation flux balance analysis

Constrained allocation flux balance analysis maximizes growth rate over steady-state fluxes subject, besides flux bounds, to one proteome-allocation constraint: a weighted sum of the carbon intake flux, the absolute values of enzymatic fluxes and the growth rate equals the proteome fraction available to growth-dependent proteins.

**Setting.** A metabolic network has stoichiometric matrix $S=(S_{\mu i})$, flux bounds $\ell_i\le u_i$, a biomass reaction whose flux is the growth rate $\lambda$, and a carbon intake reaction with flux $v_C\ge0$. Let $\mathcal E$ be the set of enzyme-catalysed reactions other than transports, exchanges, carbon intake pathways, the biomass reaction and the ATP maintenance reaction. Fix nonnegative weights $w_C$, $w_R$ and $w_i$ for $i\in\mathcal E$ (proteome fractions per unit flux or per unit growth rate) and a constant $\phi_{\max}$, the proteome fraction available to the growth-dependent parts of the sectors.

**Definition.** The constrained allocation flux balance problem is

$$
\max_{v}\ \lambda\quad\text{subject to}\quad \sum_i S_{\mu i}v_i=0\ \ \text{for all }\mu,\qquad \ell_i\le v_i\le u_i\ \ \text{for all }i,
$$

$$
w_Cv_C+\sum_{i\in\mathcal E}w_i\,|v_i|+w_R\,\lambda=\phi_{\max}.
$$

The last equation is the proteome allocation constraint: with proteome fractions $\phi_X=\phi_{X,0}+\Delta\phi_X$ of a carbon-intake sector, an enzyme sector and a ribosomal sector, growth-dependent parts $\Delta\phi_C=w_Cv_C$, $\Delta\phi_E=\sum_{i\in\mathcal E}w_i|v_i|$ and $\Delta\phi_R=w_R\lambda$, and a fixed housekeeping fraction $\phi_Q$, it is the sum rule $\phi_C+\phi_E+\phi_R+\phi_Q=1$ with $\phi_{\max}=1-\phi_Q-\phi_{C,0}-\phi_{E,0}-\phi_{R,0}$.

## Depends on

- [Feasible fluxes of flux balance analysis](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)

## Proof depends on

None.

## Expansion

*Prerequisite.* The mass-balance and bound constraints are the [feasible fluxes of flux balance analysis](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md) with right-hand side $b=0$; the problem adds the allocation constraint and maximizes $\lambda$.

*Model assumptions behind the constraint.* The linear dependences $\phi_R=\phi_{R,0}+w_R\lambda$, $\phi_C=\phi_{C,0}+w_Cv_C$ and $\phi_i=\phi_{i,0}+w_i|v_i|$ are modelling assumptions motivated by measurements in carbon-limited growth of *Escherichia coli*; the absolute value charges a protein cost for either net direction of a reversible reaction. The source relates $w_C$ to Michaelis–Menten intake kinetics, $w_C=w_{C,0}(1+K_{M,g}/[g])$ at external sugar concentration $[g]$, and takes $w_i=1/\kappa_{\mathrm{cat},i}$, $\phi_{i,0}=0$ for an irreversible saturated enzyme. Numerical values of the weights and of $\phi_{\max}$ are fitted parameters, not part of the definition.

*Linear-programming proposal.* The source proposes splitting a reversible flux as $v_i=v_i^+-v_i^-$ with $v_i^\pm\ge0$, $v_i^+\le u_i$ and $v_i^-\le-\ell_i$, and replacing $|v_i|$ by $v_i^++v_i^-$. The resulting constraints are linear when biomass composition is fixed. This substitution recovers the absolute value only when at least one of $v_i^+$ and $v_i^-$ vanishes; the bounds also presuppose $\ell_i\le0\le u_i$ for the split reactions. The page does not assert equivalence of the two optimization problems under its general setting. The source's claim that growth maximization enforces the vanishing condition needs its feasibility assumptions made precise before becoming a separate result. With a growth-rate-dependent biomass composition, the source instead scans growth rates.

## Sources

- M. Mori, T. Hwa, O. C. Martin, A. De Martino and E. Marinari, *Constrained allocation flux balance analysis*, PLOS Computational Biology 12 (2016) e1004913, <https://doi.org/10.1371/journal.pcbi.1004913>, read in the published open-access version (PubMed Central PMC4927118): Model, Eqs. (1)–(3), (5)–(6), (8)–(9), "Proteome-wide constraint", Eq. (11), and "Constrained allocation FBA", Eq. (12); Materials and Methods, "Optimization problem", Eqs. (15)–(20) and the description of the reactions entering the sum.
