# Local stability of the disease-free state under nonlinear subunit templating

**Template-assistance model.** Normal monomers $V$ are converted into misfolded subunits $S$ by templating at rate $\rho V f(S)$, where $f$ is continuously differentiable on $[0, \infty)$, $f \ge 0$ there, $f(0) = 0$, and $f'(0)$ denotes its right derivative at $0$. Subunits revert at rate $\omega$ and are degraded at rate $\delta$; aggregates (number $U$, mass $P$, nucleus size $x_0$, fragmentation rate $\beta$, clearance rate $\mu$) polymerize subunits at rate $\tau$. The single-strain system (9) is

$$\dot V = \lambda - \gamma V - \rho V f(S) + \omega S, \qquad \dot S = \rho V f(S) - (\omega + \delta) S - \tau S U + \beta x_0^2 U,$$

$$\dot U = \beta P - (\mu + 2\beta x_0) U, \qquad \dot P = \tau S U - \beta x_0^2 U - \mu P,$$

with $\lambda, \gamma, \rho, \omega, \delta, \tau, \beta, \mu, x_0$ all positive. Stability is relative to the physical states $X = \{V, S, U, P - x_0 U \ge 0\}$: only solutions that stay in $X$ are compared, and both stability notions below include that every physical state near the equilibrium starts a solution that stays in $X$ for all forward time.

**Statement.** The disease-free state $(V, S, U, P) = (\lambda/\gamma, 0, 0, 0)$ lies in $X$ and is an equilibrium. It is locally asymptotically stable if the following strict inequality holds, and unstable if the reverse strict inequality holds:

$$\frac{\lambda}{\gamma} f'(0) < \frac{\omega + \delta}{\rho}.$$

If $f'(0) = 0$, the disease-free equilibrium is Lyapunov stable.

## Remarks

The source's claims beyond the statement above.

- "Our choice is $f(S)=S\frac{S}{K+S}$" (display set inline; Lemarre et al., Sect. 3.1).
- "When the parameters $\lambda ,\gamma ,\beta ,\tau ,\mu ,x_0,\rho ,\omega ,\delta , K$ are all positive, the system (9) admits an unique positive solution for each initial condition taken in $X=\{(V,S,U,P)\in {\mathbb {R}}^4: V,S,U,P-x_0 U\ge 0\}$." (display set inline; Lemarre et al., Lemma 1)
- "The disease-free equilibrium exists for any choice of positive parameters, and is given by $(V,S,U,P)=\left( \frac{\lambda }{\gamma },0,0,0\right)$. It is locally stable if and only if $\frac{\lambda }{\gamma }f'(0) <\frac{\omega +\delta }{\rho }$. In particular when $f'(0)=0$, as with the choice $f(S)=S^2/(K+S)$ introduced in Sect. 3.1, the disease-free equilibrium is locally stable for any choice of positive parameters." (displays set inline; Lemarre et al., Proposition 1)
- "A linear templating rate would prevent co-stability as shown in Sect. 3.2, and the non-linearity introduced appears a sufficient condition for co-stability although we can only show it numerically in Sects. 3.3 and 3.5. Proving it analytically remains an open problem that we will investigate in future work." (Lemarre et al., Sect. 3.1)

## Expansion

Statement prerequisites:

- [Competitive exclusion of prion strains in the nucleated polymerization model](competitive-exclusion-in-the-multistrain-nucleated-polymerization-model.md)

## Sources

- P. Lemarre, L. Pujo-Menjouet, S. S. Sindi, "Generalizing a mathematical model of prion aggregation allows strain coexistence and co-stability by including a novel misfolded species", Journal of Mathematical Biology 78 (2019) 465–495, Section 3, System (9), Lemma 1, Proposition 1, Remark 1, Sections 3.3 and 3.5 (Figs. 4 and 7), <https://doi.org/10.1007/s00285-018-1280-4> (PMC6399074).
