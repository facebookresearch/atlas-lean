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

- Lemarre et al. choose $f(S)=S\frac{S}{K+S}$ (Sect. 3.1).
- With all of the parameters $\lambda ,\gamma ,\beta ,\tau ,\mu ,x_0,\rho ,\omega ,\delta , K$ positive, system (9) has, from every initial condition in $X=\{(V,S,U,P)\in {\mathbb {R}}^4: V,S,U,P-x_0 U\ge 0\}$, exactly one positive solution (Lemarre et al., Lemma 1).
- Whatever the positive parameters, the disease-free equilibrium exists and equals $(V,S,U,P)=\left( \frac{\lambda }{\gamma },0,0,0\right)$; it is locally stable exactly when $\frac{\lambda }{\gamma }f'(0) <\frac{\omega +\delta }{\rho }$, so that, when $f'(0)=0$, as for the choice $f(S)=S^2/(K+S)$ of Sect. 3.1, it is locally stable for all positive parameters (Lemarre et al., Proposition 1).
- Co-stability would be ruled out by a linear templating rate, as Sect. 3.2 shows, while the non-linearity they introduce seems to suffice for co-stability, though the authors can show this only numerically, in Sects. 3.3 and 3.5; an analytic proof is still open and left to future work (Lemarre et al., Sect. 3.1).

## Expansion

Statement prerequisites:

- [Competitive exclusion of prion strains in the nucleated polymerization model](competitive-exclusion-in-the-multistrain-nucleated-polymerization-model.md)

## Sources

- P. Lemarre, L. Pujo-Menjouet, S. S. Sindi, "Generalizing a mathematical model of prion aggregation allows strain coexistence and co-stability by including a novel misfolded species", Journal of Mathematical Biology 78 (2019) 465–495, Section 3, System (9), Lemma 1, Proposition 1, Remark 1, Sections 3.3 and 3.5 (Figs. 4 and 7), <https://doi.org/10.1007/s00285-018-1280-4> (PMC6399074).
