# Allman-Ane-Rhodes identifiability of GTR with gamma-distributed rates

Under the general time-reversible substitution model with Gamma-distributed rate variation across sites, the tree topology, branch lengths, normalized rate matrix and Gamma shape parameter are determined by the joint distribution of leaf site patterns for generic parameters.

Let $T$ be an unrooted binary tree with $n\ge3$ labelled leaves and positive edge lengths $t_e$, let $Q$ be a $4\times4$ time-reversible rate matrix with positive stationary distribution $\pi$, normalized so that $-\sum_i\pi_iQ_{ii}=1$, and let each site draw an independent rate $r$ from the Gamma law with shape $\alpha>0$ and mean $1$. A site evolves along edge $e$ by $e^{rt_eQ}$ from a root state drawn from $\pi$; $P_{T,t,Q,\alpha}$ denotes the resulting joint law of leaf states. Generic means outside a proper analytic subset of the parameter space.

**Theorem (Allman–Ané–Rhodes, 2008).** Under the hypotheses above, for generic parameters $(t,Q,\alpha)$ the map $(T,t,Q,\alpha)\mapsto P_{T,t,Q,\alpha}$ is injective, the topology being identifiable when $n\ge4$:

$$
P_{T,t,Q,\alpha}=P_{T',t',Q',\alpha'}\ \implies\ (T,t,Q,\alpha)=(T',t',Q',\alpha')\quad\text{for generic }(t,Q,\alpha).
$$

The proof in Section 4 of the source works with the joint distribution of three leaves written in an eigenbasis of $Q$: for generic parameters a third-order coefficient $\nu_{ijj}$ is nonzero, and the way such coefficients depend on the path lengths through $(1-d\lambda/\alpha)^{-\alpha}$ determines $\alpha$ and the eigenvalues of $Q$; the tree and the branch lengths then follow from identified pairwise distances. Pairwise distributions alone are not claimed to suffice: the source gives a two-state example in which several distance transforms do not determine the shape parameter.

## Depends on

- [GTR identifiability from the rate matrix, exact form](../identifiability-of-the-gtr-model/gtr-rate-eq-iff.md)

## Proof depends on

- [GTR identifiability from the rate matrix, exact form](../identifiability-of-the-gtr-model/gtr-rate-eq-iff.md)
- [Laplace transform of the gamma density](../../../../Probability/distributions/continuous/gamma-distribution/gamma-mgf/lintegral-gamma-pdf-mul-exp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. GTR+Gamma model and the Gamma Laplace transform (1 - d lambda/alpha)^(-alpha) in an eigenbasis of Q.
2. Three-leaf joint distribution and a generically nonzero third-order coefficient nu_ijj determining alpha and the spectrum of Q.
3. Recovery of pairwise distances, topology and branch lengths; the generic exceptional set.

## Sources

- [E. S. Allman, C. Ane and J. A. Rhodes, *Identifiability of a Markovian model of molecular evolution with gamma-distributed rates*, Advances in Applied Probability (2008)](https://doi.org/10.1239/aap/1208358894)
