# Kisliuk Precursor-Mediated Sticking Probability

When adsorption proceeds through a mobile precursor that hops between random sites until it chemisorbs or desorbs, the sticking coefficient is exactly $S(\theta)=S_0\big[1+K\theta/(1-\theta)\big]^{-1}$; it reduces to Langmuir's $S_0(1-\theta)$ at $K=1$ and stays flatter for $K<1$.

Let $\xi\in(0,1]$ be the probability that an incident molecule is trapped into the precursor state. At each visit to a site, the precursor finds the site empty with probability $1-\theta$ and filled with probability $\theta$, independently of its history, where $\theta\in[0,1)$ is the chemisorbed coverage. Over an empty site (intrinsic precursor) it chemisorbs with probability $p_a$, desorbs with probability $p_d$, and hops to a new site with probability $p_m=1-p_a-p_d$; over a filled site (extrinsic precursor) it desorbs with probability $p_d'$ and hops with probability $1-p_d'$. Assume $p_a>0$, $p_a,p_d,p_d'\ge0$, $p_a+p_d\le1$, $p_d'\le1$. Then the precursor is absorbed (chemisorbed or desorbed) with probability one, and the sticking coefficient $S(\theta)$, the probability that an incident molecule ends up chemisorbed, is

$$
S(\theta)=\frac{S_0}{1+K\theta/(1-\theta)},\qquad S_0=\frac{\xi p_a}{p_a+p_d},\qquad K=\frac{p_d'}{p_a+p_d}.
$$

**Consequences.** If $K=1$ then $S=S_0(1-\theta)$ (Langmuir sticking). If $0\le K<1$ then $S(\theta)>S_0(1-\theta)$ for all $\theta\in(0,1)$, and $S(\theta)/S_0\ge1-K\theta/(1-\theta)$, so the sticking coefficient stays close to $S_0$ up to coverages where $K\theta/(1-\theta)$ is small. If $K>1$ then $S(\theta)<S_0(1-\theta)$ on $(0,1)$.

## Context

Precursor-mediated adsorption explains why many molecules stick with nearly constant probability up to high coverage, in contrast to the direct Langmuir law. Kisliuk's model is the standard framework for fitting coverage-dependent sticking data from molecular-beam and uptake experiments.

## Depends on

None.

## Proof depends on

None.

## Expansion

Let $q$ be the probability of eventual chemisorption starting from a freshly visited random site; first-step analysis of the Markov chain gives $q=(1-\theta)(p_a+p_mq)+\theta(1-p_d')q$. The coefficient of $q$ on the left after rearrangement is $(1-\theta)(p_a+p_d)+\theta p_d'\ge(1-\theta)p_a>0$, so the per-visit absorption probability is positive and absorption occurs almost surely; summing the geometric series of hops gives the unique solution $q=(1-\theta)p_a/\big[(1-\theta)(p_a+p_d)+\theta p_d'\big]$. Multiplying by $\xi$ and dividing numerator and denominator by $(1-\theta)(p_a+p_d)$ gives the formula, and the comparisons follow from $1+K\theta/(1-\theta)$ versus $1/(1-\theta)=1+\theta/(1-\theta)$ and from $1/(1+x)\ge1-x$. The prerequisites are first-step analysis and absorption probabilities for finite-state Markov chains with geometric holding.

## Sources

- [P. Kisliuk, The sticking probabilities of gases chemisorbed on the surfaces of solids, J. Phys. Chem. Solids 3 (1957) 95–101](https://doi.org/10.1016/0022-3697%2857%2990054-9)
