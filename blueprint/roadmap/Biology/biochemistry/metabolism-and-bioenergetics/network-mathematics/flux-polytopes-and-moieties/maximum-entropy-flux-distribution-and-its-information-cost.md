# Maximum-entropy flux distribution and its information cost

On the polytope of feasible steady-state fluxes, the maximum-entropy distribution with prescribed mean growth rate has a Boltzmann density in the growth rate, with an inverse-temperature parameter; its entropy deficit relative to the uniform distribution measures the information needed to steer fluxes to that mean growth rate.

**Setting.** A metabolic network has stoichiometric coefficients $S_{i\mu}$ of metabolite $\mu$ in reaction $i$ and flux bounds $v^{\mathrm{LB}}_i\le v^{\mathrm{UB}}_i$. Its feasible steady states form the polytope

$$
P=\Bigl\{v:\ \sum_iS_{i\mu}v_i=0\ \text{for all }\mu,\ v^{\mathrm{LB}}_i\le v_i\le v^{\mathrm{UB}}_i\ \text{for all }i\Bigr\},
$$

assumed nonempty, of dimension $D\ge1$, with $dv$ the $D$-dimensional volume measure on $P$. The growth rate is the linear function $\lambda(v)=\sum_i\xi_iv_i$ of a biomass reaction with fixed coefficients $\xi_i$.

**Definition.** For $\beta\ge0$ the **maximum-entropy flux distribution** is the probability density on $P$

$$
P_\beta(v)=\frac{e^{\beta\lambda(v)}}{Z(\beta)},\qquad Z(\beta)=\int_Pe^{\beta\lambda(v)}\,dv,
$$

with mean growth rate $\bar\lambda(\beta)=\int_P\lambda(v)\,P_\beta(v)\,dv$ and entropy

$$
S(\beta)=-\int_PP_\beta(v)\log P_\beta(v)\,dv .
$$

The **information cost** of mean growth rate $\bar\lambda(\beta)$ is $I(\beta)=S(0)-S(\beta)$, the decrease of entropy from the uniform distribution $P_0$ on $P$.

Here $\log$ is the logarithm to base $2$, so $S$ and $I$ are measured in bits, the unit in which the source reports $I$. Identifying the affine hull of $P$ with $\mathbb R^D$ by an affine isometry, $P_\beta$ becomes a Lebesgue density on $\mathbb R^D$ (zero off the image of $P$), and $S(\beta)$ is its [differential entropy](../../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/differential-entropy.md), which uses natural logarithms, divided by $\ln2$; in nats, $S$ and $I$ are multiplied by $\ln2$. The value of $S$ depends on the choice of volume measure, while the difference $I(\beta)$ does not depend on rescaling the volume.

## Depends on

- [Feasible fluxes of flux balance analysis](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md)
- [Differential entropy](../../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/differential-entropy.md)

## Proof depends on

- [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md)

## Expansion

*Prerequisite.* $P$ is the set of [feasible fluxes of flux balance analysis](../../../../systems-biology/stochastic-mass-action-metabolic-control-and-flu/fba-feasible.md) with right-hand side $b=0$ (with $S$ transposed to the source's index order).

*Maximum-entropy property.* Apply the [Gibbs variational principle](../../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md) to the uniform probability measure $\nu=P_0\,dv$ on $P$ and the bounded measurable function $f=\beta\lambda$. Its tilted measure has density $P_\beta$ relative to $dv$. Among probability densities on $P$ with the same mean growth rate $\bar\lambda(\beta)$ and finite entropy, maximizing $\beta\mathbb E[\lambda]-\mathrm{KL}(\mu\|\nu)$ minimizes the relative entropy and therefore maximizes the differential entropy. In the page's bit convention,

$$
I(\beta)=\frac{\mathrm{KL}(P_\beta\,dv\|P_0\,dv)}{\ln 2}.
$$

Indeed, $\mathrm{KL}(P_\beta\,dv\|P_0\,dv)=\int_P P_\beta\ln P_\beta\,dv+\ln\operatorname{vol}_D(P)$, while $S(0)=\log_2\operatorname{vol}_D(P)$.

*Origin and scope.* The Boltzmann form, the choice of $\beta$ to match a measured mean growth rate and the two limits are presented by the source as an established formalism from earlier work, notably A. De Martino and coauthors (2016); the source's own contribution is the information-cost reading $I(\beta)$ and its experimental tests. The interpretation of $I(\beta)$ as a lower bound on the information demand of a regulatory system that realizes $P_\beta$ is the source's model interpretation, not a theorem stated here.

*Limits, as the source describes them.* At $\beta=0$ the density is uniform on $P$. The source states that as $\beta\to\infty$ the distribution collapses to a point mass at the flux-balance solution $v_{\max}$, a boundary point of $P$, and that $\bar\lambda(\beta)$ increases towards the maximal growth rate. That description presupposes that $\lambda$ has a unique maximizer on $P$. When the set of maximizers is a face of $P$ of positive dimension, no single point is singled out, and the description is not used. These limit statements are recorded as the source's description; no page here proves them.

*Measure.* The source writes integrals over $P$ with $dv$ and works with the $D$-dimensional polytope ($D=23$ in its example network), so the density is with respect to volume on $P$ itself, not on the ambient flux space.

## Sources

- D. De Martino, A. M. C. Andersson, T. Bergmiller, C. C. Guet and G. Tkačik, *Statistical mechanics for metabolic networks during steady state growth*, Nature Communications 9 (2018) 2988, <https://doi.org/10.1038/s41467-018-05417-9>, read in the published open-access version (PubMed Central PMC6065372): Methods, "General background", Eqs. (5)–(6) and the biomass function; "The network" (dimension $D$); "Maximum entropy modeling", Eqs. (7)–(8) and the limits; "Information costs of regulation", Eqs. (9)–(10).
