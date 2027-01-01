# Delay-dependent global stability of the single-delay glucose–insulin model

For the single-delay glucose–insulin model with a sigmoidal secretion function ($\gamma>1$), a Lyapunov–Krasovskii functional shows that a solution with positive initial data tends to the basal equilibrium when the secretion delay is below explicit bounds built from the maximal slope of secretion, the glucose clearance rate at basal insulin and an a priori upper bound of the solution's glucose.

**Setting.** Let $a,b,c,d,\alpha>0$, $e\ge0$, $\gamma>1$ and $\tau\ge0$, and let $f(x)=x^{\gamma}/(\alpha^{\gamma}+x^{\gamma})$ for $x>0$, the [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $\alpha$ and coefficient $\gamma$. Consider positive solutions $G(t)>0$, $I(t)>0$ of

$$G'(t)=b-e\,G(t)-a\,G(t)\,I(t),\qquad I'(t)=d\,f\bigl(G(t-\tau)\bigr)-c\,I(t),$$

with $G(t)=G_b$ for $t\in[-\tau,0)$, $G(0)=G_b+G_\Delta$ and $I(0)=I_b+I_\Delta G_\Delta$, where $G_b,I_b>0$ and $(G_b,I_b)$ is an equilibrium: $b=G_b(e+aI_b)$ and $d\,f(G_b)=c\,I_b$. Here $e$ is a first-order, insulin-independent glucose elimination rate; with $e=0$ the model is the source's form of the [discrete single-delay model](discrete-single-delay-model-of-the-ivgtt.md), with $a=K_{xgI}$, $b=T_{gh}/V_g$, $c=K_{xi}$ and $\alpha=G^*$.

For a solution with positive initial data define in turn

$$M_I=\max\{I(0),\,d/c\},\quad k_1=e+aM_I,\quad m_G=\min\{G(0),\,b/k_1\},\quad k_2=d\,f(m_G),$$

$$m_I=\min\{I(0),\,k_2/c\},\quad k_3=e+a\,m_I,\quad M_G=\max\{G(0),\,b/k_3\},$$

so that $m_G\le G(t)\le M_G$ and $m_I\le I(t)\le M_I$ for all $t\ge0$, and set

$$L=d\,\frac{(\gamma+1)^2}{4\gamma\alpha}\Bigl(\frac{\gamma-1}{\gamma+1}\Bigr)^{\frac{\gamma-1}{\gamma}},\qquad R=e+aI_b,\qquad K=aM_G .$$

$L$ is the maximum of the derivative of $d\,f$ on $(0,\infty)$.

**Statement.** If there is a constant $u>0$ such that

$$\tau<\min\Bigl\{\frac{2u}{L},\ \frac{2c}{L(R+2K)}\Bigr\}$$

and, with $M_u=\max\{L,\,Ku\}$,

$$M_u^2-4R\Bigl(u-\frac{\tau}{2}L\Bigr)\Bigl(c-\frac{\tau}{2}L(R+2K)\Bigr)<0,$$

then the equilibrium $(G_b,I_b)$ is globally asymptotically stable in the source's sense: the solution with these initial data is attracted to $(G_b,I_b)$. Since $M_u$ can depend on $G(0)$ and $I(0)$, this stability is not uniform in the initial data.

## Context

For $0<\gamma\le1$ the source states that the equilibrium is globally asymptotically stable for every $\tau\ge0$, citing an earlier theorem in item (A4); that result is not proved there or here. The source therefore considers $\gamma>1$. Choosing $u=L/K$ reduces the two conditions to explicit intervals of $\tau$ (Corollary 1 of the source), and choosing $u$ larger than $L/K$ gives another bound (Corollary 2). The source's numerical comparison of these bounds with fitted delays is an empirical illustration, not part of the theorem.

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on


- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)
- [Pointwise bounds for positive single-delay glucose–insulin solutions](single-delay-solution-bounds.md)
- [Lyapunov–Krasovskii functional for the single-delay glucose–insulin model](single-delay-lyapunov-functional.md)
- [Bound on the delayed glucose increment times the insulin deviation](single-delay-glucose-increment-bound.md)
- [Derivative bound for the single-delay Lyapunov–Krasovskii functional](single-delay-lyapunov-derivative-bound.md)

## Expansion

The [pointwise bounds](single-delay-solution-bounds.md) give the glucose and insulin estimates of Lemma 2 conditional on positivity. Two ingredients have no proof pages: positivity of trajectories from the prescribed positive data, which Li et al. cite from Palumbo, Panunzi and De Gaetano, Theorem 1, and scalar comparison in both directions, which Li et al. state without proof in Lemma 1. Comparison gives the upper insulin bound, the lower glucose bound, the lower insulin bound, and the upper glucose bound, in that order. For the lower insulin bound, the basal glucose history is also above $m_G$: $M_I\ge d/c>I_b$ and $b=G_b(e+aI_b)$ imply $m_G\le b/(e+aM_I)<G_b$.

The [functional definition](single-delay-lyapunov-functional.md) gives $V=W+U$ and records the maximal slope $L$ from (7). The [delayed-increment estimate](single-delay-glucose-increment-bound.md) integrates $G'$ over $[t-\tau,t]$ for $t\ge\tau$ and uses $G(s)\le M_G$ and $2|pq|\le p^2+q^2$ for real $p,q$. For the [derivative estimate](single-delay-lyapunov-derivative-bound.md), the mean-value point $\xi$ is between $G(t-\tau)$ and $G_b$, not necessarily between the delayed and current glucose values. Take $\xi=G_b$ when $G(t-\tau)=G_b$. Splitting $G(t-\tau)-G_b$ at $G(t)$ isolates the delayed increment. The bounds $0\le df'(\xi)\le L$ and $0\le uaG(t)\le Ku$ give $|df'(\xi)-uaG(t)|\le M_u$. Differentiating $U$ cancels the history integrals in the upper bound for $W'$. These intermediate calculations and the maximal-slope property have no separate proof pages.

The quadratic-form check also has no separate page: the delay condition makes both diagonal decay coefficients positive, and the discriminant condition makes their product greater than $M_u^2/4$. Thus the derivative bound is strictly negative whenever the current deviations are not both zero. The remaining step is to identify a Lyapunov–Krasovskii convergence theorem for retarded functional differential equations and verify that its hypotheses apply to this trajectory, using the derivative estimate on $t>\tau$. Li et al. neither identify that theorem nor prove the convergence implication.

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", *Mathematical Biosciences* 235(2) (2012) 128–137, <https://doi.org/10.1016/j.mbs.2011.11.005>; cited in the accepted author manuscript deposited in PubMed Central, <https://pmc.ncbi.nlm.nih.gov/articles/PMC4332817/>, whose numbering is used here: Section 3.1, model (1), its initial conditions, parameter domains and $f$, and model (3); Section 3.2, item (A4); Section 4, Lemmas 1–2, definitions (7)–(8) of $L$, $R$, $K$, Theorem 3 with conditions (9)–(10) and its proof, Remark 2, and Corollaries 1–2. The source's display (2) for $d$ and its listed correspondence for $d$ are not adopted; this page states the equilibrium conditions of model (1) directly.
