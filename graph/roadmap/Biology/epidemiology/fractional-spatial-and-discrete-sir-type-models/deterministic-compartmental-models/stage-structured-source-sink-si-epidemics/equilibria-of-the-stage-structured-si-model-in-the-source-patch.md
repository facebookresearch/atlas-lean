# Equilibria of the stage-structured SI model in the source patch

**Model.** In patch $i \in \{1,2\}$ hosts are susceptible or infected juveniles ($J_{S,i}, J_{I,i}$) and adults ($A_{S,i}, A_{I,i}$), with $N_i$ the total. Infection is lifelong (no recovery), only susceptible adults reproduce, and juveniles mature at rate $\alpha$. In the source patch,

$$\begin{aligned}
\dot J_{S,1} &= pr\Big(1 - \frac{N_1}{k}\Big)A_{S,1} - \beta_1J_{S,1}\frac{J_{I,1}+A_{I,1}}{N_1} - \alpha J_{S,1} - \mu_SJ_{S,1},\\
\dot J_{I,1} &= \beta_1J_{S,1}\frac{J_{I,1}+A_{I,1}}{N_1} - \mu_IJ_{I,1},\\
\dot A_{S,1} &= \alpha J_{S,1} - \beta_1A_{S,1}\frac{J_{I,1}+A_{I,1}}{N_1} - \mu_SA_{S,1},\\
\dot A_{I,1} &= \beta_1A_{S,1}\frac{J_{I,1}+A_{I,1}}{N_1} - \mu_IA_{I,1},
\end{aligned}$$

where $r$ is the birth rate, $k$ the carrying capacity, $p$ the fraction of offspring retained in patch $1$ (the fraction $1-p$ recruits into the sink patch $2$, which has the same structure plus this inflow), and $\mu_S, \mu_I$ the death rates of susceptible and infected hosts. Write $R_{0,i} = \beta_i/\mu_I$, $R_\alpha = \alpha/\mu_I$, $R_s = \mu_S/\mu_I$, $R_p = p/\mu_I$.

**Proposition.**
1. If $R_{0,1} < 1$, the disease-free equilibrium of patch $1$ is locally asymptotically stable (and likewise for patch $2$ with $R_{0,2}$).
2. If $R_{0,1} > 1$, any endemic equilibrium of patch $1$, with total infected $I_1^* = J_{I,1}^* + A_{I,1}^*$, has

$$J_{S,1}^* = \frac{I_1^*}{(R_{0,1}-1)(\lambda_1+1)},\quad A_{S,1}^* = \frac{\lambda_1 I_1^*}{(R_{0,1}-1)(\lambda_1+1)},\quad J_{I,1}^* = \frac{I_1^*}{\lambda_1+1},\quad A_{I,1}^* = \frac{\lambda_1 I_1^*}{\lambda_1+1},$$

with adult-to-juvenile ratio $\lambda_1 = R_\alpha/(R_{0,1} + R_s - 1)$ in both classes; in particular the prevalence is $I_1^*/N_1^* = 1 - 1/R_{0,1}$. The total infected is

$$I_1^* = \frac{k(R_{0,1} - 1)\big[rR_pR_\alpha - (R_{0,1} + R_s + R_\alpha - 1)(R_{0,1} + R_s - 1)\big]}{rR_pR_\alpha R_{0,1}},$$

and an endemic equilibrium of patch $1$ exists if and only if this value is positive. It vanishes at $R_{0,1} = 1$ and at $R_{0,1} = 1 + \tfrac{R_\alpha}{2}\big(-1 \pm \sqrt{1 + 4rR_p/R_\alpha}\big) - R_s$.
3. *(No disease-free or endemic equilibrium.)* Patch $1$ has a disease-free equilibrium (with positive population) if and only if $\alpha pr > \mu_S(\alpha + \mu_S)$; it is $A_{S,1}^{*,0} = k\big[1 - \mu_S(\mu_S + \alpha)/(\alpha pr)\big]/(1 + \mu_S/\alpha)$, $J_{S,1}^{*,0} = (\mu_S/\alpha)A_{S,1}^{*,0}$, $J_{I,1}^{*,0} = A_{I,1}^{*,0} = 0$. If $\alpha pr < \mu_S(\alpha + \mu_S)$, it has neither a disease-free nor an endemic equilibrium, so the only equilibrium left for the source population is the extinction equilibrium $0$.

Section 3.1.3 of arXiv:2402.06779 prints that the Jacobian determinant at the extinction equilibrium "equals $(\mu_I + \lambda)^2(\mu_S + \lambda)(\lambda + \alpha + \mu_S)$, which has all negative roots. Moreover, this implies that the extinction equilibrium is stable." The page does not state the stability of the extinction equilibrium. That polynomial leaves out the birth term $pr(1 - N_1/k)A_{S,1}$, whose linearization at $0$ is $prA_{S,1}$; with it, the linearization of $(J_{S,1}, A_{S,1})$ on the disease-free set has determinant $\mu_S(\alpha + \mu_S) - \alpha pr$, which is negative when $\alpha pr > \mu_S(\alpha + \mu_S)$. The printed conclusion therefore does not follow from the printed polynomial, and no source states a corrected stability result; convergence of infected trajectories to $0$ is observed there numerically only.

The sink patch inherits its dynamics from $A_{S,1}^*$ through recruitment; a healthy source can rescue an otherwise extinct sink when the recruitment fraction $1-p$ is large enough.

## Proof sketch

At an endemic equilibrium the infected-class equations give $\beta_1 (S/N_1) = \mu_I$ for both stages, i.e. the susceptible fraction is $1/R_{0,1}$, so $J_{S}+A_S = I^*/(R_{0,1}-1)$. The juvenile and adult equations then give the same stage ratio $\lambda_1$ among susceptibles (from $\alpha J_S = (\beta_1 I/N + \mu_S)A_S$ with $\beta_1 I/N = \mu_I(R_{0,1}-1)$) and among infecteds. Substituting into the birth equation gives $rR_p\lambda_1(1 - N_1^*/k) = R_{0,1} + R_s + R_\alpha - 1$, so $N_1^* = k\big[rR_pR_\alpha - (R_{0,1}+R_s+R_\alpha-1)(R_{0,1}+R_s-1)\big]/(rR_pR_\alpha)$ and $I_1^* = (1 - 1/R_{0,1})N_1^*$. Since $R_{0,1} + R_s - 1 > R_s$, the bracket is positive only if $rR_pR_\alpha > R_s(R_s + R_\alpha)$, that is $\alpha pr > \mu_S(\alpha+\mu_S)$.

For item 3, a disease-free equilibrium has $J_{I,1} = A_{I,1} = 0$ and $J_{S,1}, A_{S,1} > 0$. The adult equation gives $A_{S,1} = \alpha J_{S,1}/\mu_S$, and the juvenile equation then gives $pr(1 - N_1/k)\,\alpha/\mu_S = \alpha + \mu_S$, that is $1 - N_1/k = \mu_S(\alpha + \mu_S)/(\alpha pr)$, which has a solution $N_1 \in (0, k)$ if and only if $\alpha pr > \mu_S(\alpha + \mu_S)$. If $\alpha pr < \mu_S(\alpha + \mu_S)$, the bracket in $I_1^*$ is negative (first paragraph), so for $R_{0,1} > 1$ there is no endemic equilibrium, and for $R_{0,1} \le 1$ the prevalence $1 - 1/R_{0,1} \le 0$ rules one out as well.

## Sources

- Jimmy Calvo-Monge, Jorge Arroyo-Esquivel, Alyssa Gehman and Fabio Sanchez, "Source-Sink Dynamics in a Two-Patch SI Epidemic Model with Life Stages and No Recovery from Infection", *Bulletin of Mathematical Biology* 86 (2024), 102, <https://doi.org/10.1007/s11538-024-01328-7>. Preprint version: arXiv:2402.06779 (2024), model equations, disease-free stability propositions and Remark 2 (the explicit disease-free equilibrium (6)), the endemic equilibrium proposition for patch 1 with its remark on roots, and the extinction-equilibrium discussion (Section 3.1.3), <https://doi.org/10.48550/arXiv.2402.06779>.
