# Rare-allele site frequency spectrum of the Feller branching diffusion with recurrent mutation

Consider a biallelic site in a diploid population of time-varying effective size $N_e(\tau)$ (scaled by a reference size $N_0 > 0$ so that $t = \tau / (2N_0) \ge 0$ and $\rho(t) = N_e(2N_0 t)/N_0$ is positive, continuous, and bounded away from zero on $[0, \infty)$). Let $\theta = 4N_0 \mu > 0$ be the population-scaled recurrent mutation rate into the focal rare allele, and let $\gamma = 4N_0 h s \in \mathbb{R}$ be its population-scaled heterozygous selection coefficient. In the rare-allele regime, linearizing the Wright–Fisher diffusion around small allele frequency $x \ge 0$ gives the Feller continuous-state branching diffusion with immigration whose generator is

$$\mathcal{L}_t = \frac{1}{2}(\gamma x + \theta)\,\frac{\partial}{\partial x} + \frac{x}{2\rho(t)}\,\frac{\partial^2}{\partial x^2}.$$

Fix a haploid sample size $n \ge 1$ satisfying $n / \rho(t) > \gamma$ for all $t \ge 0$ (automatic for neutral or deleterious alleles $\gamma \le 0$), and approximate binomial sampling of the rare allele by Poisson sampling, defining the rare-allele sampling probabilities

$$p_k(t) = \mathbb{E}\!\left[e^{-n X(t)}\,\frac{(n X(t))^k}{k!}\right], \qquad k \in \mathbb{N}_0.$$

**Theorem.** Under the Feller branching diffusion with generator $\mathcal{L}_t$ started from a monomorphic site $X(0) = 0$ (so $p_k(0) = \delta_{k,0}$):

1. *(Birth–death-with-immigration ODE system.)* The Poisson-sampled rare-allele probabilities satisfy the time-inhomogeneous linear birth–death-with-immigration forward equations

$$\frac{d}{dt} p_k(t) = \bigl(f + (k - 1)b(t)\bigr) p_{k-1}(t) - \bigl(f + k(b(t) + d(t))\bigr) p_k(t) + (k + 1)d(t)\,p_{k+1}(t)$$

for $k \in \mathbb{N}_0$ (with the convention $p_{-1} \equiv 0$), where the immigration, per-capita birth, and per-capita death rates are

$$f = \frac{n\theta}{2}, \qquad b(t) = \frac{n}{2\rho(t)}, \qquad d(t) = \frac{n}{2\rho(t)} - \frac{\gamma}{2}.$$

2. *(Exact Bell-polynomial sampling formula.)* For every $t \ge 0$ and $k \in \mathbb{N}_0$,

$$p_k(t) = e^{-\xi_0}\,\frac{B_k(\xi_1, \dots, \xi_k)}{k!},$$

where $B_k$ is the $k$-th complete Bell polynomial ($B_0 = 1$) and

$$\xi_0 = \int_0^t f\bigl(1 - \alpha(t; s)\bigr)\,ds, \qquad \xi_i = i! \int_0^t f\,q_i(t; s)\,ds \quad (i \ge 1),$$

with single-origin extinction probability $\alpha(t; s)$ and single-origin sample-count probabilities $q_i(t; s)$ given for $0 \le s \le t$ by

$$R(t; s) = \int_s^t \bigl(b(u) - d(u)\bigr)\,du = \frac{\gamma}{2}(t - s), \qquad W(t; s) = 1 + \int_s^t b(u)\,e^{R(t; u)}\,du,$$

$$\alpha(t; s) = 1 - \frac{e^{R(t; s)}}{W(t; s)}, \qquad \beta(t; s) = 1 - \frac{1}{W(t; s)}, \qquad q_i(t; s) = \bigl(1 - \alpha(t; s)\bigr)\bigl(1 - \beta(t; s)\bigr)\beta(t; s)^{i-1} \quad (i \ge 1).$$

3. *(Multiallelic rare-allele independence.)* At a locus with one common ancestral allele and multiple rare derived alleles $(X_1, \dots, X_r)$ whose linearized joint generator is $\sum_{j=1}^r \mathcal{L}_t^{(j)}$ with allele-specific parameters $(\theta_j, \gamma_j)$ and independent Poisson sampling given $(X_1, \dots, X_r)$, the factorized density $\varphi(x_1, \dots, x_r; t) = \prod_{j=1}^r \varphi_j(x_j; t)$ solves the joint Fokker–Planck equation with zero boundary flux, so the rare minor-allele counts are independent and each obeys item 2 with its own $(\theta_j, \gamma_j)$.

## Depends on

- [Bell-polynomial transition law for time-inhomogeneous linear birth–death processes with immigration](../../../../Probability/branching-processes/inhomogeneous-birth-death-with-immigration/bell-polynomial-law-for-inhomogeneous-birth-death-with-immigration.md)
- [Complete Bell polynomials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-autonomous-functions/complete-bell-polynomial.md)

## Informally uses

- [Has Pointwise Generator](../../../../Probability/branching-processes/feller-branching-diffusion/has-pointwise-generator.md)
- [Independent-Poisson model of latent mutations under variable population size](../poisson-mutation-on-the-kingman-genealogy/latent-recurrent-mutations-of-rare-variants/independent-poisson-model-of-latent-mutations-under-variable-population-size.md)

## Expansion

1. Apply Dynkin's formula $\frac{d}{dt}\mathbb{E}[g_k(X(t))] = \mathbb{E}[\mathcal{L}_t g_k(X(t))]$ to the Poisson test functions $g_k(x) = e^{-nx}(nx)^k/k!$, differentiating $g_k$ once and twice and collecting coefficients of $p_{k-1}, p_k, p_{k+1}$ to obtain Eq. (1) (SI §1.2).
2. Check that the condition $n/\rho(t) > \gamma$ makes $f, b(t), d(t)$ positive, bounded, and continuous on $[0, t]$, and invoke the Giorno–Nobile Bell-polynomial transition law from zero ($j = 0$, $t_0 = 0$) to obtain Eq. (2).
3. Verify the algebraic equivalence (SI §3.3) between the Kendall-form parameters $(\alpha(t; s), \beta(t; s), W(t; s), R(t; s))$ and Giorno–Nobile's $(A(t \mid 0), \Lambda(t \mid 0), M(t \mid 0))$, checking $1 - \alpha(t; s) = e^{R(t)-R(s)}/(1 + e^{R(t)}(A(t) - A(s)))$ and $\sum_{k=0}^\infty p_k(t) = 1$.
4. Establish the product-solution factorization for multiallelic rare loci via separation of variables and zero-flux boundary conservation (SI §2).

## Sources

- J. G. Schraiber, J. P. Spence, and M. D. Edge, "Estimation of demography and mutation rates from one million haploid genomes", *The American Journal of Human Genetics* 112(9) (2025), 2152–2166, <https://doi.org/10.1016/j.ajhg.2025.07.008> (PMC12461025), Methods ("Approximate sampling formula for rare alleles", Eqs. (1)–(2)) and Supplemental Information §§1.2, 2, 3.1–3.3, Eq. (8).
- V. Giorno and A. G. Nobile, "Bell Polynomial Approach for Time-Inhomogeneous Linear Birth–Death Process with Immigration", *Mathematics* 8(7) (2020), 1123, <https://doi.org/10.3390/math8071123>, Section 2.1, Proposition 2, Eqs. (12)–(14).
