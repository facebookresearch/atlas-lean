# The Q-process and quasi-stationarity under selection

For the neutral Wright–Fisher diffusion without mutation, $L_0 = \frac12x(1 - x)\partial_x^2$, the function $h(x) = x(1 - x)$ is the first eigenfunction of the killed generator with eigenvalue $-1$, $L_0h = -h$. Griffiths, Jenkins and Spanò (2018, Section 3.2, equation (25)) show that the space-time transform by $e^th(x)$ turns the killed transition density $f_{0,0}$ into $f_{2,2}(x, y; t) = e^tf_{0,0}(x, y; t)\,y(1 - y)/(x(1 - x))$, the transition density of the Wright–Fisher diffusion with generator

$$\tfrac12x(1 - x)\partial_x^2 + (1 - 2x)\partial_x,$$

that is, with mutation parameters $\theta_1 = \theta_2 = 2$. This is the Q-process, the neutral diffusion conditioned never to be absorbed: the conditional law given survival up to a time $T$ converges as $T \to \infty$ to this $h$-transform, as in the general construction of Cattiaux, Collet, Lambert, Martínez, Méléard and San Martín (2009, Section 6). Its stationary law is the Beta$(2, 2)$ law with density $6x(1 - x)$. It differs from the quasi-stationary (Yaglom) law of the killed process, which Griffiths, Jenkins and Spanò (Section 2) obtain as proportional to the first orthogonal polynomial times the speed density, here the uniform law on $(0, 1)$: the stationary density of the Q-process is proportional to $h$ times the Yaglom density, in line with Cattiaux et al. (2009, Remark 6.3), where the stationary measure of the Q-process is absolutely continuous with respect to the quasi-stationary distribution. The stochastic domination that Remark 6.3 adds for their models does not carry over to this interval: the Beta$(2, 2)$ and uniform laws are distinct with the same mean $1/2$, so neither dominates the other stochastically. With selection the Q-process is stated on [Kimura equation and replicator dynamics as Shahshahani–Wasserstein gradient flows](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/gradient-flow-structure-of-evolutionary-models/kimura-equation-and-replicator-dynamics-as-shahshahani-wasserstein-gradient-flows.md): for the Kimura equation with fitness potential $V$, the law of the Q-process is $w\widetilde p/\langle w, \widetilde p\rangle$ for the principal Dirichlet eigenfunction $w$ of the backward operator, and its stationary density is proportional to $w^2e^{-2V/\kappa}/\Theta$; with $V = 0$, $\Theta(x) = x(1 - x)$ and $\kappa = 1$ this gives $w = h$ and the Beta$(2, 2)$ law above. That selected Q-process and its stationary law are not restated here. What remains for selection is the first eigenfunction of the killed selected generator, the oblate spheroidal function of Song and Steinrücken (2012, Algorithm 1) for genic selection without mutation, and the Yaglom density computed from it (Griffiths, Jenkins and Spanò, Section 1).

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)
- [Transition kernel of the neutral Wright–Fisher diffusion](../construction-and-markov-properties-of-wright-fisher/wright-fisher-semigroup-and-moment-duality/wf-transition-kernel.md)
- [Wright–Fisher generator with two-way mutation](../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Beta density as Wright's stationary density](../wright-fisher-diffusion-with-mutation/beta-pdfreal-eq-wright-density.md)
- [The uniform law is quasi-stationary for the neutral Wright–Fisher diffusion](uniform-quasi-stationary-law-of-the-neutral-wright-fisher-diffusion.md)
- [Yaglom limit of the neutral Wright–Fisher diffusion](yaglom-limit-of-the-neutral-wright-fisher-diffusion.md)

## Proof depends on

- [The first Dirichlet mode and the neutral Wright–Fisher transform](neutral-dirichlet-mode-and-transform.md)
- [Neutral Wright–Fisher paths conditioned on long survival](neutral-long-survival-path-limit.md)
- [The stationary law of the neutral Wright–Fisher Q-process](neutral-q-process-stationary-law.md)
- [Positive first Dirichlet mode under genic selection](positive-dirichlet-mode-under-genic-selection.md)
- [Yaglom density of the Wright–Fisher diffusion under genic selection](yaglom-density-under-genic-selection.md)

## Sources

- R. C. Griffiths, P. A. Jenkins and D. Spanò, Wright–Fisher diffusion bridges, Theor. Popul. Biol. 122 (2018), 67–77; Sections 1, 2 and 3.2 and equation (25) in the numbering of the arXiv version, arXiv:1703.00208v3. <https://doi.org/10.1016/j.tpb.2017.09.005>
- P. Cattiaux, P. Collet, A. Lambert, S. Martínez, S. Méléard and J. San Martín, Quasi-stationary distributions and diffusion models in population dynamics, Ann. Probab. 37 (2009), 1926–1969, Section 6 and Remark 6.3. <https://doi.org/10.1214/09-AOP451>
- S. Méléard and D. Villemonais, Quasi-stationary distributions and population processes, Probab. Surveys 9 (2012), 340–410. <https://doi.org/10.1214/11-PS191>
- Y. S. Song and M. Steinrücken, A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection, Genetics 190 (2012), 1117–1129, Algorithm 1. <https://doi.org/10.1534/genetics.111.136929>
