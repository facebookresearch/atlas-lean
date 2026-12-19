# Boltzmann flux distribution and entropy-based information cost

On the polytope of feasible steady-state fluxes, the Boltzmann density in the growth rate has an inverse-temperature parameter; its entropy deficit relative to the uniform distribution is the source's information cost of the resulting mean growth rate.

**Setting.** A metabolic network has stoichiometric coefficients $S_{i\mu}$ of metabolite $\mu$ in reaction $i$ and flux bounds $v^{\mathrm{LB}}_i\le v^{\mathrm{UB}}_i$. Its feasible steady states form the polytope

$$
P=\Bigl\{v:\ \sum_iS_{i\mu}v_i=0\ \text{for all }\mu,\ v^{\mathrm{LB}}_i\le v_i\le v^{\mathrm{UB}}_i\ \text{for all }i\Bigr\},
$$

assumed nonempty, of dimension $D\ge1$, with $dv$ the $D$-dimensional volume measure on $P$. The growth rate is the linear function $\lambda(v)=\sum_i\xi_iv_i$ of a biomass reaction with fixed coefficients $\xi_i$.

**Definition.** For $\beta\ge0$ the **Boltzmann flux distribution** is the probability density on $P$

$$
P_\beta(v)=\frac{e^{\beta\lambda(v)}}{Z(\beta)},\qquad Z(\beta)=\int_Pe^{\beta\lambda(v)}\,dv,
$$

with mean growth rate $\bar\lambda(\beta)=\int_P\lambda(v)\,P_\beta(v)\,dv$ and entropy

$$
S(\beta)=-\int_PP_\beta(v)\log P_\beta(v)\,dv .
$$

The **information cost** of mean growth rate $\bar\lambda(\beta)$ is $I(\beta)=S(0)-S(\beta)$, the decrease of entropy from the uniform distribution $P_0$ on $P$.

Here $\log$ is the logarithm to base $2$, so $S$ and $I$ are measured in bits, the unit in which the source reports $I$.

## Expansion

*Prerequisite.* $P$ is the set of [feasible fluxes of flux balance analysis](../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md) with right-hand side $b=0$.

*Origin.* The source cites earlier work by A. De Martino and coauthors (2016) for both the Boltzmann formalism and the information cost in Eq. (10).

*At zero inverse temperature.* The density is uniform on the feasible polytope.

Statement prerequisites:

- [Feasible fluxes of flux balance analysis](../../stochastic-reaction-networks-and-simulation/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)

## Sources

- D. De Martino, A. M. C. Andersson, T. Bergmiller, C. C. Guet and G. Tkačik, *Statistical mechanics for metabolic networks during steady state growth*, Nature Communications 9 (2018) 2988, <https://doi.org/10.1038/s41467-018-05417-9>, published open-access version (PubMed Central PMC6065372): Methods, "General background", Eqs. (5)–(6) and the biomass function; "The network" (dimension $D$); "Maximum entropy modeling", Eqs. (7)–(8); "Information costs of regulation", Eqs. (9)–(10).
