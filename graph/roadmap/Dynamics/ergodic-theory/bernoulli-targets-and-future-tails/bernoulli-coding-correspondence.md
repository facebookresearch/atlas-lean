# Bernoulli coding correspondence

Let $G\curvearrowright(X,\mu)$ be an aperiodic probability-measure-preserving action of a countable group $G$. Write $\operatorname{Stab}(x)=\{g\in G:g\cdot x=x\}$ for the stabilizer of $x$, let $\theta$ be its distribution, and let

$$
\mu=\int_{\Gamma\leq G}\mu_\Gamma\,d\theta(\Gamma)
$$

be the disintegration of $\mu$ with respect to the stabilizer map. Aperiodicity is the hypothesis that almost every orbit is infinite.

Let $G\curvearrowright(Y,\nu)$ be a factor via $f:X\to Y$. Thus $f$ is measurable, pushes $\mu$ to $\nu$, and intertwines the actions. Set $\nu_\Gamma=f_*(\mu_\Gamma)$ and $\mathcal F=f^{-1}(\mathcal B(Y))$, where $\mathcal B(Y)$ is the Borel $\sigma$-algebra of $Y$.

Fix a non-trivial, possibly uncountable probability space $(L,\lambda)$, and let $\beta$ be its partition into points. Use the [left-action convention for the Bernoulli shift](bernoulli-shift-over-a-countable-group.md).

The following classes of objects are naturally in one-to-one correspondence:

1. $G$-equivariant maps $q:X\to L^G$ for which $q\times f$ is a factor map onto

   $$
   G\curvearrowright\left(L^G\times Y,\int_{\Gamma\leq G}
   \lambda^{\Gamma\backslash G}\times\nu_\Gamma\,d\theta(\Gamma)\right).
   $$

2. Borel measure-preserving maps $Q:(X,\mu)\to(L,\lambda)$ such that $\alpha=Q^{-1}(\beta)$ is $G$-Bernoulli over $\mathcal F$, in Seward's terminology in §3.

The correspondence is given by

$$
q(x)(g)=Q(g^{-1}\cdot x)
$$

for $g\in G$ and $x\in X$.

## Expansion

- Record the definitions this statement uses that the quoted passages do not give: the stabilizer type $\theta$ of an aperiodic action and the disintegration of $\mu$ with respect to the stabilizer map, the measure $\lambda^{\Gamma\backslash G}$ on $L^G$, and a partition that is $G$-Bernoulli over a $G$-invariant sub-$\sigma$-algebra (Seward, §3).
- Decompose the proof of Lemma 3.3 into separately stated, sourced prerequisites.

## Depends on

- [Bernoulli shift over a countable group](bernoulli-shift-over-a-countable-group.md)
- [Measurable partition modulo null sets](../kolmogorov-sinai-entropy/is-measurable-partition.md), for finite observations modulo null sets.

## Proof depends on

- Seward, §3, proof of Lemma 3.3.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101 (refereed); [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), §3, Lemma 3.3, arXiv PDF p. 10 (the correspondence and its hypotheses); §2, arXiv PDF p. 8 (factor actions).
