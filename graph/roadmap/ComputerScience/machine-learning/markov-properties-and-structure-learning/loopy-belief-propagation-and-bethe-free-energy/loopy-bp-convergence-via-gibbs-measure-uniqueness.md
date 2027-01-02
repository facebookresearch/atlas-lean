# Tatikonda-Jordan: loopy belief propagation converges when the computation-tree Gibbs measure is unique

Synchronous loopy belief propagation computes exact root marginals of truncated computation trees, so uniqueness of the Gibbs measure on the infinite computation tree forces its beliefs to converge from any positive start.

**Theorem (Tatikonda–Jordan).** Let $p$ be a pairwise Markov random field with nonempty finite state spaces and strictly positive potentials on a finite connected graph $G$. Run synchronous (parallel) sum-product updates from strictly positive normalized initial messages $m^{(0)}_{u\to v}$. For a vertex $v$, let $T_v$ be the computation tree (universal cover of $G$ rooted at $v$) with potentials lifted from $G$. Then for every $t\ge1$, the belief $b^{(t)}_v$ equals the root marginal of the lifted model on the depth-$t$ ball of $T_v$ in which each leaf $w$ at depth $t$, a copy of a vertex $u$ reached from its parent copy of $u'$, carries the extra single-site weight $m^{(0)}_{u''\to u}$ multiplied over the neighbours $u''\ne u'$ of $u$ in $G$. If the lifted specification on the infinite tree $T_v$ admits a unique Gibbs measure for every $v$, then the beliefs $b^{(t)}_v$ converge as $t\to\infty$, for every positive initialization, to a limit independent of the initialization. A sufficient condition is Dobrushin's condition $\sup_u\sum_{w}\rho_{uw}<1$, where $\rho_{uw}$ is the maximal total variation change of the conditional law at $u$ when the spin at $w$ is changed.

## Expansion

The unfolding identity is proved by induction on $t$ from the update equations. Uniqueness of the Gibbs measure means the influence of boundary conditions on the root marginal vanishes as the depth grows, so beliefs from different positive initial messages coalesce; Dobrushin's uniqueness criterion gives an explicit sufficient condition. Convergence is asserted for beliefs; convergence of normalized messages needs a separate argument. A good expansion adds pages for computation trees, the unfolding identity with its boundary weights, Gibbs specifications on infinite trees and Dobrushin's criterion.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Ising specification as a Markov kernel](../../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/ising-spec-full.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Ising specification as a Markov kernel](../../../../StatisticalMechanics/gibbs-states-and-phase-transitions/dlr-states-of-the-ising-model/ising-spec-full.md)

## Sources

- S. Tatikonda, M. I. Jordan, *Loopy belief propagation and Gibbs measures*, Proceedings of UAI 2002, 2002 (arXiv:1301.0605v1). Sections 3-5 (computation tree, Gibbs measures and convergence theorem). <https://arxiv.org/abs/1301.0605v1>
