# Delay-dependent global stability of the single-delay glucose–insulin model

For the single-delay glucose–insulin model with a sigmoidal secretion function ($\gamma>1$), a Lyapunov–Krasovskii functional shows that a solution with positive initial data tends to the basal equilibrium when the secretion delay is below explicit bounds built from the maximal slope of secretion, the glucose clearance rate at basal insulin and an a priori upper bound of the solution's glucose.

**Setting.** Let $a,b,c,d,\alpha>0$, $e\ge0$, $\gamma>1$ and $\tau\ge0$, and let $f(x)=x^{\gamma}/(\alpha^{\gamma}+x^{\gamma})$ for $x>0$, the [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $\alpha$ and coefficient $\gamma$. Consider positive solutions $G(t)>0$, $I(t)>0$ of

$$G'(t)=b-e\,G(t)-a\,G(t)\,I(t),\qquad I'(t)=d\,f\bigl(G(t-\tau)\bigr)-c\,I(t),$$

with $G(t)=G_b$ for $t\in[-\tau,0)$, $G(0)=G_b+G_\Delta$ and $I(0)=I_b+I_\Delta G_\Delta$, where $G_b,I_b>0$ and $(G_b,I_b)$ is an equilibrium: $b=G_b(e+aI_b)$ and $d\,f(G_b)=c\,I_b$. With $e=0$ this is the [discrete single-delay model](discrete-single-delay-model-of-the-ivgtt.md) in the notation $a=K_{xgI}$, $b=T_{gh}/V_g$, $c=K_{xi}$, $d=T_{igmax}/V_i$, $\alpha=G^*$; $e$ is a first-order, insulin-independent glucose elimination rate.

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

then the equilibrium $(G_b,I_b)$ is globally asymptotically stable in the source's sense: the solution with these initial data tends to $(G_b,I_b)$. Since $K$ depends on $G(0)$ and $I(0)$, the condition, and hence the stability it gives, is not uniform in the initial data.

## Context

For $0<\gamma\le1$ the source states that the equilibrium is globally asymptotically stable for every $\tau\ge0$, citing an earlier theorem in item (A4); that result is not proved there or here. The source therefore considers $\gamma>1$. Choosing $u=L/K$ reduces the two conditions to explicit intervals of $\tau$ (Corollary 1 of the source), and choosing $u$ larger than $L/K$ gives another bound (Corollary 2). The source's numerical comparison of these bounds with fitted delays is an empirical illustration, not part of the theorem.

## Depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [Discrete single-delay model of the intravenous glucose tolerance test](discrete-single-delay-model-of-the-ivgtt.md)
- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Expansion

This node still needs a prerequisite that has no page: a Lyapunov–Krasovskii theorem for retarded functional differential equations, which turns the negative definiteness of $dV/dt$ below into convergence of the solution; the source states the conclusion without naming the theorem it uses. A good expansion adds that page and keeps the argument below.

The bounds on $G$ and $I$ follow from positivity of solutions and the comparison $h'\le p-qh\Rightarrow h(t)\le p/q+(h(0)-p/q)e^{-qt}$ (and its reverse), applied to each equation in turn (Lemmas 1–2 of the source). The functional is $V=W+U$ with

$$W=\tfrac12u\,(G-G_b)^2+\tfrac12(I-I_b)^2,$$

$$U=\tfrac12RL\int_{t-\tau}^{t}\!\int_{z}^{t}(G(s)-G_b)^2\,ds\,dz+\tfrac12KL\int_{t-\tau}^{t}\!\int_{z}^{t}(I(s)-I_b)^2\,ds\,dz .$$

The mean value theorem writes $d\bigl(f(G(t-\tau))-f(G_b)\bigr)=(df)'(\xi)\bigl(G(t-\tau)-G(t)+G(t)-G_b\bigr)$ with $0\le(df)'(\xi)\le L$; for $t\ge\tau$, where $G$ is continuous on $[t-\tau,t]$ (the initial history may jump at $0$), the difference $G(t)-G(t-\tau)$ is the integral of $G'$ over $[t-\tau,t]$, bounded by Young's inequality using $R$ and $K$, so the functional argument is run for $t\ge\tau$; and $|(df)'(\xi)-uaG|\le M_u$. Along solutions,

$$\frac{dV}{dt}\le-R\Bigl(u-\frac{\tau}{2}L\Bigr)(G-G_b)^2+M_u|G-G_b||I-I_b|-\Bigl(c-\frac{\tau}{2}L(R+2K)\Bigr)(I-I_b)^2,$$

a quadratic form that the two conditions make negative definite.

## Sources

- J. Li, M. Wang, A. De Gaetano, P. Palumbo and S. Panunzi, "The range of time delay and the global stability of the equilibrium for an IVGTT model", *Mathematical Biosciences* 235(2) (2012) 128–137, <https://doi.org/10.1016/j.mbs.2011.11.005>; accepted author manuscript of the published article read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC4332817/> (MathML displays; numbering below is that manuscript's): Section 3.1, model (1) with its initial conditions and parameter domains, and $f$; Section 3.2, item (A4) (the case $\gamma\le1$); Section 4, Lemmas 1–2 (the bounds $m_I,M_I,m_G,M_G$), definitions (7)–(8) of $L$, $R$, $K$, Theorem 3 with conditions (9)–(10), its proof, Remark 2 (non-uniformity), and Corollaries 1–2. The manuscript's display (2) prints $d=cI_b/(1+(\alpha/G_b)^{\gamma})$ and its parameter list prints $d=T_{iGmax}V_I$; both contradict the equilibrium $(G_b,I_b)$ of model (1) that the manuscript requires, so this page states the equilibrium conditions themselves, $b=G_b(e+aI_b)$ and $d\,f(G_b)=cI_b$, which agree with the steady-state relation $T_{igmax}=K_{xi}I_bV_i\,(1+(G_b/G^*)^{\gamma})/(G_b/G^*)^{\gamma}$ of the source below.
- S. Panunzi, P. Palumbo and A. De Gaetano, "A discrete Single Delay Model for the Intra-Venous Glucose Tolerance Test", *Theoretical Biology and Medical Modelling* 4(1) (2007) 35, <https://doi.org/10.1186/1742-4682-4-35>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2072949/>, Methods, steady-state relations for $T_{gh}$ and $T_{igmax}$ (MathML).
