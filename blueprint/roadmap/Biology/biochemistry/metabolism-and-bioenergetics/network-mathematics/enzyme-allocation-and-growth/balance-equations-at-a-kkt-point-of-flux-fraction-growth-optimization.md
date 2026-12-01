# Balance equations at a KKT point of flux-fraction growth optimization

At a point satisfying the Karush–Kuhn–Tucker conditions of flux-fraction growth maximization (density and protein nonnegativity constraints), each reaction is either inactive or balances its marginal growth effect against the density multiplier; the multiplier and the marginal growth effects are explicit in the flux fractions, the turnover times and their sensitivities.

**Setting.** Use the [flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md) with growth function $\mu(f)=M^a_rf_r/(f^{\mathsf T}\tau(f))$. Let $U\subseteq\mathbb R^N$ be open, with $\tau(f)=\tau(\rho Mf,x)$ continuously differentiable on $U$, every $\tau_j(f)\ne0$ and $f^{\mathsf T}\tau(f)\ne0$ on $U$. Write $E^l_j=\partial\tau_l/\partial f_j$ for the indirect time elasticities, $E_j$ for the vector $(E^l_j)_l$, $\partial_j=\partial/\partial f_j$, and $b^a=M^a_rf_r$. Consider the problem of maximizing $\mu(f)$ over $f\in U$ subject to $\gamma^{\mathsf T}f=1$ and $f\odot\tau(f)\ge0$, with Lagrangian

$$
L(f,\lambda,\theta)=\mu(f)+\lambda(\gamma^{\mathsf T}f-1)+\theta^{\mathsf T}\bigl(f\odot\tau(f)\bigr).
$$

Let $f\in U$ with $\mu(f)\ne0$ and $b^a\ne0$, and suppose there are $\lambda\in\mathbb R$ and $\theta\in\mathbb R^N$ with $\gamma^{\mathsf T}f=1$, $f\odot\tau(f)\ge0$, $\partial_jL(f,\lambda,\theta)=0$ and $\theta_jf_j\tau_j(f)=0$ for every $j$.

**Statement.**

1. The marginal growth effects are $\displaystyle\partial_j\mu=\frac{\mu}{b^a}\bigl(M^a_j-\mu\tau_j-\mu f^{\mathsf T}E_j\bigr)$.
2. For every reaction $j$, $\ \bigl(\partial_j\mu+\lambda\gamma_j\bigr)f_j=0$.
3. The density multiplier is $\displaystyle\lambda=-\sum_jf_j\,\partial_j\mu=\frac{\mu^2}{b^a}\,f^{\mathsf T}Ef$.
4. Consequently $(M^a_r-\mu\tau_r-\mu f^{\mathsf T}E_r)f_r=0$ for the ribosome, $(\tau_e+f^{\mathsf T}E_e)f_e=0$ for every enzymatic reaction, and $(\tau_s+f^{\mathsf T}E_s-f^{\mathsf T}Ef\,\gamma_s)f_s=0$ for every transport reaction.

## Depends on

- [Flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md)

## Proof depends on

- [Flux-fraction formulation of growth balance analysis](flux-fraction-formulation-of-growth-balance-analysis.md)

## Expansion

*Proof.* (1) $\partial_j(f^{\mathsf T}\tau)=\tau_j+f^{\mathsf T}E_j$ and $\partial_j(M^a_rf_r)=M^a_j$, so the quotient rule and $f^{\mathsf T}\tau=b^a/\mu$ give the formula. (2) Stationarity reads $\partial_j\mu+\lambda\gamma_j+\theta_j\tau_j+\sum_l\theta_lf_lE^l_j=0$. Complementary slackness with $\tau_l\ne0$ gives $\theta_lf_l=0$, so the last sum vanishes and $\theta_j\tau_j=-(\partial_j\mu+\lambda\gamma_j)$. The source's Eq. (51), $\theta_j=-(\partial_j\mu+\lambda\gamma_j)/\tau_j$, is this solved stationarity condition, the multiplier term having been dropped legitimately by complementary slackness; the page writes that step out. Multiplying by $f_j$ and using $\theta_jf_j\tau_j=0$ gives the claim. (3) Summing (2) over $j$ and using $\gamma^{\mathsf T}f=1$ gives $\lambda=-\sum_jf_j\partial_j\mu$; by (1), $\sum_jf_j\partial_j\mu=(\mu/b^a)(b^a-\mu f^{\mathsf T}\tau-\mu f^{\mathsf T}Ef)=-(\mu^2/b^a)f^{\mathsf T}Ef$. (4) Insert (1) and (3) into (2) with $M^a_j=0$ for $j\ne r$, $\gamma_r=\gamma_e=0$, and divide by the nonzero factor $\mu^2/b^a$ (for $e$ and $s$) or $\mu/b^a$ (for $r$).

*What the hypothesis covers, and what is not settled.* The source states that these balance equations are necessary conditions for the global optimum of the growth optimization problem, obtained from the Karush–Kuhn–Tucker conditions. KKT multipliers exist at a local maximizer only under a constraint qualification, which the source does not state or verify for the nonlinear constraints $f\odot\tau(f)\ge0$. The page therefore assumes the KKT conditions at the point rather than deriving them from optimality. The source also notes that other stationary points satisfy the same equations when the problem is non-convex. The main text treats only the protein constraints $f\odot\tau(f)\ge0$, not the reactant constraints $Mf\ge0$; the source says the same necessary conditions hold with the latter under the assumption that zero-concentration metabolites take part in no active reaction, with the calculation in its supporting text, which was not read. That extension is not stated here.

*Relation to the full-rank balance equation.* For models whose active matrix is square and invertible, the [balance equation of optimal density-constrained growth](../../../../systems-biology/metabolic-networks/growth-balance-analysis/balance-equation-of-optimal-density-constrained-growth.md) states the optimality condition in terms of marginal net benefits of concentrations; the present conditions are stated in flux fractions and do not require knowing the active reactions in advance. The two are not shown equivalent here.

*Interpretation.* A reaction with $f_j\ne0$ must have $\partial_j\mu+\lambda\gamma_j=0$, that is $\theta_j=0$; a reaction with $\theta_j\ne0$ is inactive. The multipliers $\theta_j$ are the source's shadow prices of the scaled protein concentrations $\tau_jf_j$.

## Sources

- H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, *Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth*, PLoS Computational Biology 19 (2023) e1011156, <https://doi.org/10.1371/journal.pcbi.1011156>, read in the published open-access version (PubMed Central PMC10275479), MathML: "Growth analysis", Eqs. (22)–(24); "Growth optimality", Eqs. (25)–(29); Methods, Eqs. (49)–(59).
