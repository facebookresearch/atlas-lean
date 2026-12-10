# Posterior inconsistency for contemporaneous data

This page asks what a Bayesian posterior on the $\Lambda$-measure of a $\Lambda$-coalescent with recurrent mutation learns, as the sample size grows, from the type counts of a sample taken from a stationary population at a single time.

**Setting.** A $\Lambda$-coalescent, parametrised by a probability measure $\Lambda$ on $[0,1]$, merges any $k$ of $p$ blocks at rate $\lambda_{p,k}=\Lambda(\{0\})\mathbf 1_{k=2}+\int_{(0,1]}(1-r)^{p-k}r^{k-2}\Lambda(dr)$. It is the genealogy of the $\Lambda$-Fleming–Viot process $(\mathbf X_t)_{t\ge0}$, which gives the relative type frequencies of the population and takes values in the simplex $\Delta_d=\{\mathbf x\in[0,1]^d:\sum_ix_i=1\}$. Mutations occur at rate $\theta/2$ along lineages with a transition matrix on $d$ types. The data are type counts $\mathbf n=(n_1,\dots,n_d)\in\mathbb N^d$ of samples of size $n=\sum_in_i$. A Bayesian prior $Q$ is placed on $\Lambda$, so $Q$ is a probability measure on the space $\mathcal M_1([0,1])$ of probability measures on $[0,1]$. The posterior of a Borel set $A\subseteq\mathcal M_1([0,1])$ is $Q(A\mid\mathbf n)=\int_A\mathbf P^\Lambda_n(\mathbf n)\,Q(d\Lambda)\big/\int\mathbf P^\Lambda_n(\mathbf n)\,Q(d\Lambda)$, where $\mathbf P^\Lambda_n(\mathbf n)$ is the probability under $\Lambda$ that a sample of size $n$ has type counts $\mathbf n$. The stationary density of type frequencies under $\Lambda$ is written $\pi^\Lambda$. It is the density on $\Delta_d$, with respect to Lebesgue measure, of the stationary law of the $\Lambda$-Fleming–Viot process, which is assumed unique.

**Theorem.** If the sample is taken at a single time and $\mathbf x=\lim_n\mathbf n/n$ is the limiting relative type frequency vector, then
$$\lim_{n\to\infty}Q(A\mid\mathbf n)=\frac{\int_A\pi^\Lambda(\mathbf x)\,Q(d\Lambda)}{\int\pi^\Lambda(\mathbf x)\,Q(d\Lambda)},$$
where $\pi^\Lambda$ is the stationary density of type frequencies under $\Lambda$. This is positive for every Borel set $A$ with $\int_A\pi^\Lambda(\mathbf x)\,Q(d\Lambda)>0$, in particular for every $A$ with $Q(A)>0$ when $\pi^\Lambda(\mathbf x)>0$ for all $\Lambda$, whatever $\Lambda$ generated the data: no nontrivial prior is consistent.

The source states positivity "for any $A \in \mathcal B(\mathcal M_1([0,1]))$ which intersects the support of $Q$" (Theorem 1). The page differs because a $Q$-null set can meet the support of $Q$, for example a singleton $\{\Lambda\}$ in the support of a prior without atoms, and then both integrals over $A$ vanish.

## Depends on

- [Pitman's merger rate](../../../coalescents/merger-rate.md)

## Proof depends on

None.

## Expansion

At one time point, the sample reveals (as $n\to\infty$) one draw $\mathbf x$ from the stationary law of the $\Lambda$-Fleming–Viot process, and a single draw cannot identify the generator, so the posterior converges to a nondegenerate reweighting of the prior.

## Sources

- Jere Koskela, Paul A. Jenkins and Dario Spanò, "Bayesian non-parametric inference for $\Lambda$-coalescents: Posterior consistency and a parametric method", *Bernoulli* 24(3) (2018), 2122–2153. <https://doi.org/10.3150/16-BEJ923>
- Preprint version (the locators in this item follow its numbering): Jere Koskela, Paul A. Jenkins, Dario Spanò, "Bayesian non-parametric inference for $\Lambda$-coalescents: consistency and a parametric method", arXiv:1512.00982: Theorem 1 (inconsistency for contemporaneous data). <https://doi.org/10.48550/arXiv.1512.00982>
