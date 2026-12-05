# Bounds on one intervention risk without overlap

Fix a binary assignment arm. Where that arm is possible, its contribution to the population risk is determined under consistency and conditional exchangeability. Where it is impossible, its contribution can range from zero to the mass of those strata.

Let $p$ be a probability table on $S\times\{0,1\}^2$ for finite $S$, with entries for stratum $X$, assignment $T$ and observed outcome $Y$. Fix $t\in\{0,1\}$. Write $K_t,M_t,a_{xt},w_x$ for the [supported risk sum, missing arm mass, arm cell mass and stratum mass](supported-risk-sum-and-missing-arm-mass.md). Consider all laws $Q$ of $(X,T,Y(0),Y(1))$ with binary potential outcomes such that $(X,T,Y(T))$ has law $p$ and $Y(t)$ is conditionally independent of $T$ given $X$. No overlap or cross-stratum restriction on the missing risks is assumed. The smallest and largest population risks for the fixed intervention are

$$
\min_Q Q(Y(t)=1)=K_t,\qquad \max_Q Q(Y(t)=1)=K_t+M_t.
$$

## Proof

For $w_x>0$ let $r_t(x)=Q(Y(t)=1\mid X=x)$. If $a_{xt}>0$, conditioning on $T=t$ and then using consistency gives $r_t(x)=p_{xt1}/a_{xt}$. If $a_{xt}=0$, the risk is bounded by zero and one. Weighting by $w_x$ gives the two inequalities without ever dividing by zero.

Both bounds are realized. Draw $X$ with masses $w_x$, and $T$ in a positive-weight stratum with $Q(T=1\mid X=x)=a_{x1}/w_x$. Independently of $T$ conditional on $X$, draw Bernoulli potential outcomes with the observed risks in supported cells. In the missing cells of arm $t$, assign success probability zero for the minimum and one for the maximum; in missing cells of the other arm choose any probability. Conditional laws at zero-weight strata are immaterial. Observing $Y(T)$ gives exactly $p$: for either $j\in\{0,1\}$ the success mass in cell $(x,j)$ is $a_{xj}r_j(x)=p_{xj1}$, and the failure mass is $a_{xj}-p_{xj1}$. Both are zero on a missing cell. These are bounds on an intervention risk for a given population law, not confidence limits estimated from a sample.

## Expansion

**Derived two-arm calculation.** The theorem above fixes one intervention. To compare two interventions, now require conditional exchangeability for **both** $Y(0)$ and $Y(1)$, and impose no other restrictions on their joint law. Subtracting the arm bounds gives outer limits $K_1-K_0-M_0$ and $K_1+M_1-K_0$ for $E_Q[Y(1)-Y(0)]$. Two separate arm bounds alone do not establish attainability by one law.

For the additional joint construction, take $0\le\lambda\le1$. Keep the observed risks in supported cells, set missing arm-1 risks to $\lambda$ and missing arm-0 risks to $1-\lambda$. Given $X$, draw the two Bernoulli outcomes independently of each other and of the original assignment rule. This single law preserves every observed cell and gives contrast $K_1-K_0-M_0+\lambda(M_0+M_1)$. Thus the limits and everything between them are attainable in this finite binary model. The derived interval is a singleton precisely when both arms occur in every positive-mass stratum: its width is $M_0+M_1$, and no such stratum can lack both arms. This joint conclusion is not the one-arm statement above.

In the reminder example, the two arm risks with full overlap are $0.55$ and $0.45$. When half the population cannot receive a reminder, the treated-arm minimum and maximum become $0.15$ and $0.65$; the control risk remains $0.45$. The resulting contrast ranges from $-0.30$ to $0.20$. Removing the unsupported group would change the target population. Without exchangeability, the distinct [no-assumption treatment bounds](../../nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sound.md) need not agree with these limits.

## Depends on

- [Supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md)
- [Observed outcome from potential outcomes](../../nonparametric-survival/potential-outcomes-and-causal-identification/observed.md)
- [Conditional independence given a discrete variable](../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)

## Proof depends on

- [Supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md)
- [Observed outcome from potential outcomes](../../nonparametric-survival/potential-outcomes-and-causal-identification/observed.md)
- [Conditional independence given a discrete variable](../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)
- [Decomposition of an integral over the fibers of a finite covariate](integral-eq-sum-preimage.md)

## Sources

- S. Khan, M. Saveski and J. Ugander, [*Off-policy Evaluation Beyond Overlap: Sharp Partial Identification Under Smoothness*](https://proceedings.mlr.press/v235/khan24b.html), ICML 2024, §§3–4: equation (1) splits a single policy value over supported and unsupported regions. In the “Boundedness assumptions” case, equation (2) and the discussion immediately following give the extrema on the unsupported region. The statement specializes those formulas to a fixed arm, a finite covariate and binary outcomes with bounds zero and one. It does not use the paper's Lipschitz model.
- P. Ding, [*A First Course in Causal Inference*, public lecture notes](https://arxiv.org/pdf/2305.18793v1), Chapter 10, Theorem 10.1, and the overlap discussion after Theorem 11.2. Section 18.2 illustrates subtracting bounds for two means under different assumptions; it is not a source for the joint attainability construction in the expansion.
