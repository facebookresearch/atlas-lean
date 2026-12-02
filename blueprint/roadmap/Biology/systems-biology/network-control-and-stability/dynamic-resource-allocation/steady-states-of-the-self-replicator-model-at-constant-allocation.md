# Steady states of the self-replicator model at constant allocation

For a constant allocation strictly between 0 and 1, the right-hand sides of the self-replicator model vanish at the precursor-free boundary point, which lies outside the state space, and the model has an explicit steady state with positive growth rate.

**Setting.** Use the [self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md), with constants $E_M>0$ and $K>0$, state space $\Omega=(0,\infty)\times(0,1)$, and a constant control $\alpha\in(0,1)$. A steady state is a point at which both right-hand sides of the model vanish.

**Statement.**

1. At the point $(p,r)=(0,1)$, which lies outside $\Omega$, both right-hand sides of the model vanish and the growth rate $\frac{p}{K+p}\,r$ is $0$. It is not a steady state in $\Omega$.
2. Let

    $$
    p^*=\frac{(1-\alpha)E_M-\alpha+\sqrt{\bigl[(1-\alpha)E_M-\alpha\bigr]^2+4\alpha(1-\alpha)E_MK}}{2\alpha},\qquad r^*=\alpha .
    $$

    Then $(p^*,r^*)$ is a steady state of the model, and its growth rate $\frac{p^*}{K+p^*}\,\alpha$ is positive.

## Depends on

- [Self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md)

## Proof depends on

- [Self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md)

## Remarks

The source describes the point $(0,1)$ as a trivial steady state allowing no growth in the absence of precursors, and the point of part 2 as a steady state with a positive growth rate; it refers to its first supporting text for the analysis. This page does not state that there are no other steady states. The source also states that the steady state with positive growth is stable and the trivial one unstable; stability is not part of this page.

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, published open-access version (PubMed Central PMC4784908): Methods, "Steady-state analysis of model", the trivial steady state $(0,1)$ "allowing no growth in the absence of precursors" and Eq. (21), "a steady state with a positive growth rate".
