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

**Steady states at constant allocation.** For a constant control $\alpha\in(0,1)$ the source gives two steady states: the trivial one $(p,r)=(0,1)$, which lies on the boundary of $\Omega$, and the steady state with positive growth

$$
p^*=\frac{(1-\alpha)E_M-\alpha+\sqrt{\bigl[(1-\alpha)E_M-\alpha\bigr]^2+4\alpha(1-\alpha)E_MK}}{2\alpha},\qquad r^*=\alpha .
$$

The growth rate at the positive steady state is maximal over $\alpha$ at

$$
\alpha^*_{\mathrm{opt}}=\frac{E_M+\sqrt{KE_M}}{E_M+2\sqrt{KE_M}+1},\qquad \mu^*_{\mathrm{opt}}=\frac{E_M}{E_M+2\sqrt{KE_M}+1};
$$

the corresponding steady state $(p^*_{\mathrm{opt}},r^*_{\mathrm{opt}})$ is the growth-optimal steady state.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Domain, as in the source.* The source's S3 Text (Section S3.1) takes the state space $\Omega=\mathbb R_+^*\times(0,1)$ and the admissible controls $\mathcal U=\{\alpha:\mathbb R\to[0,1]\mid\alpha\text{ measurable}\}$. Only the restriction of $\alpha$ to $[0,\infty)$ enters the system, so the page states controls on $[0,\infty)$. Existence, uniqueness and invariance statements for solutions are not part of this page.

*Origin of the variables.* The source's dimensional model has precursor and gene-expression-machinery concentrations $p$ and $r$, a metabolic rate constant $e_M$, a machinery rate constant $k_R$, a half-saturation constant $K_R$ and a conversion factor $\beta$; the nondimensional variables are $\hat p=\beta p$, $\hat r=\beta r$, $\hat t=k_Rt$, with $E_M=e_M/k_R$ and $K=\beta K_R$, written here without hats.

*Steady states.* The steady-state formulas are the source's Eqs. (21)–(22), derived in its S1 Text. Its main-text steady-state analysis expresses $r^*$ and $\mu^*$ in terms of $p^*$ and optimizes the growth rate with respect to $p^*$. The source also states that the positive steady state is stable and the trivial one unstable; stability is not part of this page.

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, published open-access version (PubMed Central PMC4784908): Results, "Solution of the optimal control problem", Eqs. (11)–(13) (nondimensional model and growth rate) and Eq. (10) (admissible controls with values in $[0,1]$); Methods, "Steady-state analysis of model" (the two steady states), Eqs. (21)–(22); Supporting Information S3 Text (published supplementary PDF), Section S3.1 (state space $\mathbb R_+^*\times(0,1)$, measurable controls $\mathbb R\to[0,1]$).
