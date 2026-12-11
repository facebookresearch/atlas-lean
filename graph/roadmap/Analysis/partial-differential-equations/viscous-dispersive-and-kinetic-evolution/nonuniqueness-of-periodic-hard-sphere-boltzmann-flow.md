# Nonuniqueness of global renormalized periodic hard-sphere Boltzmann flow, as a statement

Use $z=(x,v)\in(\mathbb R/\mathbb Z)^3\times\mathbb R^3$ with unit spatial volume and Lebesgue velocity measure. For $w\in\mathbb R^3$, $\omega\in S^2$, take $b=|(v-w)\cdot\omega|$ and $v'=v-((v-w)\cdot\omega)\omega$, $w'=w+((v-w)\cdot\omega)\omega$. The collision gain and loss are the integrals of $bF(x,v')F(x,w')$ and $bF(x,v)F(x,w)$ over $dw\,d\omega$, using unnormalized sphere area. Write $Q=Q^+-Q^-$ and $M(v)=(2\pi)^{-3/2}e^{-|v|^2/2}$.

This is the statement that there exist one almost-everywhere nonnegative, essentially velocity-bounded initial density $f_0$ with integrable $f_0(1+|v|^2+|\log f_0|)$, and two global evolutions $F,G$ with that initial trace. For either evolution $F$:

- On $t\ge0$ it is jointly almost-everywhere strongly measurable; at every time it is almost-everywhere nonnegative and has the same finite-moment and measurability conditions as $f_0$ (but need not have bounded velocity support). Its moment integral is uniformly bounded on each finite time slab. $F(0)=f_0$ a.e., and integration against every bounded measurable phase test is continuous in $t\ge0$. Use $0|\log 0|=0$.
- The two collision integrands are integrable in $(w,\omega)$ at almost every phase-time in each finite slab. The separate gain and loss divided by $1+F/M$ are integrable on every finite slab.
- For each $C^1$ function $\beta$ on $[0,\infty)$ with $\beta(0)=0$ and $|\beta'(s)|\le C/(1+s)$, and each smooth spatially periodic test $\phi(t,x,v)$ of compact time and velocity support, the spacetime integrand below is integrable and satisfies

    $$
    \int_{t\ge0} [M\beta(F/M)(\partial_t+v\cdot\nabla_x)\phi+\beta'(F/M)Q\phi]\,dt\,dz
    +\int M\beta(f_0/M)\phi(0,x,v)\,dz=0.
    $$

    Use the right derivative of $\beta$ at zero. For every smooth spatially periodic time-compact $\psi(t,x)$, the analogous integrable transport identity holds with $F$ replacing $M\beta(F/M)$ and no collision term (local mass).
- At each $t\ge0$ the total momentum $\int v F(t)\,dz$ equals that of $f_0$ and $\int |v|^2 F(t)\,dz\le\int |v|^2 f_0\,dz$. The relative entropy $\int(F\log(F/M)-F+M)\,dz$ plus the time-integral from $0$ to $t$ of its nonnegative dissipation is at most the initial relative entropy. The dissipation is $\frac14\int b\,(A-B)\log(A/B)\,dx\,dv\,dw\,d\omega$ for $A=F(x,v')F(x,w')$, $B=F(x,v)F(x,w)$, continued by zero when both vanish and by $+\infty$ when exactly one vanishes.

There is a common $T>0$ on which both are strongly $L^1$ continuous on the closed interval $[0,T]$ and both **unrenormalized** collision gains and losses are spacetime integrable. At some $t\in[0,T]$ the two phase densities are not equal almost everywhere. This does not assert local momentum or local energy conservation. In the entropy inequality each real relative entropy is converted to an extended nonnegative real by taking its maximum with zero; the integrated dissipation is then added on the solution side. In the dissipation, the kernel multiplies the extended production with the convention $0\cdot(+\infty)=0$.

Silvestre (2022, lecture notes) writes that renormalized solutions give a very weak notion of global solution in the cutoff case, and that "The uniqueness of solutions within this class is currently unknown". Nonuniqueness for hard spheres on the torus has been claimed in an OpenAI preprint, "Nonuniqueness for the periodic hard-sphere Boltzmann equation" (23 September 2026).

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.BoltzmannNonuniqueness.nonuniqueness` in the challenge file [lean/ComparatorChallenges/BoltzmannNonuniqueness.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoltzmannNonuniqueness.lean#L19-L209), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BoltzmannNonuniqueness.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- L. Silvestre, *Regularity estimates and open problems in kinetic equations*, [arXiv:2204.06401](https://arxiv.org/abs/2204.06401) (2022), read in its HTML version: Section 2.2, the paragraph on well-posedness. These are lecture notes; the published chapter (The IMA Volumes in Mathematics and its Applications, Springer, 2023, 101–148, <https://doi.org/10.1007/978-3-031-34089-5_3>) was not read.
- OpenAI, *Nonuniqueness for the periodic hard-sphere Boltzmann equation* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nonuniqueness-for-the-periodic-hard-sphere-Boltzmann-equation-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
