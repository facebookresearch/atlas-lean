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

**Steady states at constant allocation.** For a constant control $\alpha\in(0,1)$ the vector field also vanishes at $(p,r)=(0,1)$, a point on the boundary of $\Omega$ and not a state of the model; inside $\Omega$ the steady state with positive growth is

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

*Domain, as in the source.* The source's S3 Text (Section S3.1) takes the state space $\Omega=\mathbb R_+^*\times(0,1)$ and the admissible controls $\mathcal U=\{\alpha:\mathbb R\to[0,1]\mid\alpha\text{ measurable}\}$. Only the restriction of $\alpha$ to $[0,\infty)$ enters the system, so the page states controls on $[0,\infty)$. The source also refers to the unique solution in $\Omega$ for each admissible control and initial state; the page defines the system and does not assert existence, uniqueness or invariance of $\Omega$.

*Origin of the variables.* The source's dimensional model has precursor and gene-expression-machinery concentrations $p$ and $r$, a metabolic rate constant $e_M$, a machinery rate constant $k_R$, a half-saturation constant $K_R$ and a conversion factor $\beta$; the nondimensional variables are $\hat p=\beta p$, $\hat r=\beta r$, $\hat t=k_Rt$, with $E_M=e_M/k_R$ and $K=\beta K_R$, written here without hats.

*Steady states.* Setting $dr/dt=0$ with $p,r>0$ gives $r=\alpha$; substituting into $dp/dt=0$ gives a quadratic equation in $p$ whose positive root is $p^*$. The source states that the positive steady state is stable (both Jacobian eigenvalues negative) and derives $\alpha^*_{\mathrm{opt}}$ and $\mu^*_{\mathrm{opt}}$ by maximizing the steady-state growth rate; both derivations are in its first supporting text and are not reproduced here, so the page records the stated formulas as part of the model's description rather than as separate results.

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, read in the published open-access version (PubMed Central PMC4784908): Results, "Solution of the optimal control problem", Eqs. (11)–(13) (nondimensional model and growth rate) and Eq. (10) (admissible controls with values in $[0,1]$); Methods, "Steady-state analysis of model", Eqs. (21)–(22); Supporting Information S3 Text, Section S3.1 (state space $\mathbb R_+^*\times(0,1)$, measurable controls $\mathbb R\to[0,1]$), read from the rendered pages of the published supplementary PDF.
