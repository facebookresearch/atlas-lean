# Self-replicator model of dynamic resource allocation

A two-variable model of a growing cell in which a time-dependent control $\alpha$ divides protein synthesis between the gene-expression machinery and metabolic enzymes; the nondimensional precursor level $p$ and machinery fraction $r$ evolve under a nutrient-quality parameter $E_M$, and the growth rate is the machinery fraction times a saturating function of precursors.

**Setting.** Fix constants $E_M>0$ (nutrient quality) and $K>0$ (half-saturation constant). An admissible control is a measurable function $\alpha:[0,\infty)\to[0,1]$. The state space is $\Omega=(0,\infty)\times(0,1)$.

**Definition.** For an admissible control $\alpha$ and an initial state $(p_0,r_0)\in\Omega$, the self-replicator model is the system

$$
\frac{dp}{dt}=(1-r)\,E_M-(1+p)\,\frac{p}{K+p}\,r,
$$

$$
\frac{dr}{dt}=\frac{p}{K+p}\,r\,\bigl(\alpha(t)-r\bigr),
$$

with $(p(0),r(0))=(p_0,r_0)$, and its growth rate is

$$
\mu(t)=\frac{p(t)}{K+p(t)}\,r(t).
$$

A solution has $(p(t),r(t))\in\Omega$ for every $t\ge0$. Both state functions are absolutely continuous on every finite interval $[0,T]$. The two differential equations hold for Lebesgue-almost every $t\ge0$; the growth-rate identity holds for every $t\ge0$.

## Expansion

*Domain, as in the source.* The source's S3 Text (Section S3.1) takes the state space $\Omega=\mathbb R_+^*\times(0,1)$ and the admissible controls $\mathcal U=\{\alpha:\mathbb R\to[0,1]\mid\alpha\text{ measurable}\}$. Only the restriction of $\alpha$ to $[0,\infty)$ enters the system, so the page states controls on $[0,\infty)$. Existence, uniqueness and invariance statements for solutions are not part of this page.

*Origin of the variables.* The source's dimensional model has precursor and gene-expression-machinery concentrations $p$ and $r$, a metabolic rate constant $e_M$, a machinery rate constant $k_R$, a half-saturation constant $K_R$ and a conversion factor $\beta$; the nondimensional variables are $\hat p=\beta p$, $\hat r=\beta r$, $\hat t=k_Rt$, with $E_M=e_M/k_R$ and $K=\beta K_R$, written here without hats.

*Steady states.* The steady states at constant allocation and the growth-optimal constant allocation are on the pages [steady states of the self-replicator model at constant allocation](steady-states-of-the-self-replicator-model-at-constant-allocation.md) and [growth-optimal constant allocation of the self-replicator model](growth-optimal-constant-allocation-of-the-self-replicator-model.md).

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, published open-access version (PubMed Central PMC4784908): Results, "Solution of the optimal control problem", Eqs. (11)–(13) (nondimensional model and growth rate) and Eq. (10) (admissible controls with values in $[0,1]$); Supporting Information S3 Text (published supplementary PDF), Section S3.1 (state space $\mathbb R_+^*\times(0,1)$, measurable controls $\mathbb R\to[0,1]$).
