# Local stability of the disease-free state under nonlinear subunit templating

**Template-assistance model.** Normal monomers $V$ are converted into misfolded subunits $S$ by templating at rate $\rho V f(S)$, where Lemarre et al. take $f(S) = S^2/(K + S)$ with $K > 0$ (Sect. 3.1); Proposition 1 below holds for any continuously differentiable $f \ge 0$ on $[0, \infty)$ with $f(0) = 0$. Subunits revert at rate $\omega$ and are degraded at rate $\delta$; aggregates (number $U$, mass $P$, nucleus size $x_0$, fragmentation rate $\beta$, clearance rate $\mu$) polymerize subunits at rate $\tau$. The single-strain system (9), as encoded by its Jacobian, is

$$\dot V = \lambda - \gamma V - \rho V f(S) + \omega S, \qquad \dot S = \rho V f(S) - (\omega + \delta) S - \tau S U + \beta x_0^2 U,$$

$$\dot U = \beta P - (\mu + 2\beta x_0) U, \qquad \dot P = \tau S U - \beta x_0^2 U - \mu P,$$

with all rate constants positive. For $f(S) = S^2/(K + S)$, solutions starting in $X = \{V, S, U, P - x_0 U \ge 0\}$ exist, are unique and stay in $X$ (Lemma 1).

**Proposition 1.** The disease-free equilibrium $(V, S, U, P) = (\lambda/\gamma, 0, 0, 0)$ exists for all positive parameters (since $f(0) = 0$); it is locally asymptotically stable if the following strict inequality holds, and unstable if the reverse strict inequality holds:

$$\frac{\lambda}{\gamma} f'(0) < \frac{\omega + \delta}{\rho}.$$

In particular, if $f'(0) = 0$ (as for $f(S) = S^2/(K + S)$), the disease-free equilibrium is locally stable for every choice of positive parameters.

**Remark.** Numerically, Lemarre et al. find parameter regions where an endemic equilibrium is locally stable as well, so that the outcome depends on the initial condition (Sects. 3.3 and 3.5, Figs. 4 and 7); this co-stability is not proved analytically there (Remark 1). For a linear templating rate $f(S) = S$ they show that co-stability is impossible (Remark 1).

## Expansion

At the disease-free state the Jacobian is block triangular with eigenvalues $-\gamma$, two eigenvalues of the aggregate block that are negative, and $\rho(\lambda/\gamma) f'(0) - \omega - \delta$, the linear growth rate of a small subunit population. A templating rate with $f'(0) = 0$ makes that eigenvalue $-(\omega + \delta) < 0$ regardless of the other parameters, so small inocula die out; that large inocula can still establish, making the outcome depend on the inoculum, is shown only numerically in the source. With a linear templating rate such co-stability is impossible (Remark 1). In the multistrain version each strain has its own subunit species, so strains no longer compete directly for the same polymerization substrate, which is what lets several strains coexist stably over wide parameter ranges, unlike the classical model.

Statement prerequisites:

- [Competitive exclusion of prion strains in the nucleated polymerization model](competitive-exclusion-in-the-multistrain-nucleated-polymerization-model.md)

## Sources

- P. Lemarre, L. Pujo-Menjouet, S. S. Sindi, "Generalizing a mathematical model of prion aggregation allows strain coexistence and co-stability by including a novel misfolded species", Journal of Mathematical Biology 78 (2019) 465–495, Section 3, System (9), Lemma 1, Proposition 1, Remark 1, Sections 3.3 and 3.5 (Figs. 4 and 7), <https://doi.org/10.1007/s00285-018-1280-4> (PMC6399074).
