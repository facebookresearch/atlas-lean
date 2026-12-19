# Park-Darwiche: MAP explanation in Bayesian networks is NP^PP-complete

Deciding whether some assignment to a chosen subset of variables, with the remaining unobserved variables summed out, has joint probability with the evidence above a threshold is $\mathrm{NP}^{\mathrm{PP}}$-complete, and NP-complete on polytrees.

**Theorem (complexity of MAP).** Let MAP be the decision problem: given a Bayesian network over finite variables with rational tables, evidence $e$ on a set $E$, a set $M$ of variables disjoint from $E$ and a rational threshold $t$, decide whether there is an assignment $m$ to $M$ with

$$
P(M=m,E=e)=\sum_{w}P(M=m,W=w,E=e)>t,
$$

where $W$ is the set of remaining variables. Then MAP is $\mathrm{NP}^{\mathrm{PP}}$-complete. Restricted to networks whose underlying undirected graph is a forest (polytrees), MAP remains NP-complete. By contrast, the most probable explanation problem, in which $W=\varnothing$, is NP-complete in general and polynomial for networks of bounded treewidth. The threshold concerns the joint objective $P(m,e)$, which is meaningful also when $P(E=e)=0$; for $P(E=e)>0$ it is equivalent to thresholding the posterior $P(m\mid e)$ at $t/P(E=e)$.

## Expansion

Membership follows by guessing $m$ and asking a PP oracle whether the summed probability exceeds $t$. Hardness reduces E-MAJSAT, the canonical $\mathrm{NP}^{\mathrm{PP}}$-complete problem, to MAP by encoding existential variables as $M$ and counting variables as summed-out nodes. A good expansion adds pages for E-MAJSAT, the network encoding of a Boolean formula, and the polytree reduction from 3-SAT.

## Depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)
- [Induced width of an ordering](../../probabilistic-graphical-models/induced-width-of-an-ordering.md)

## Proof depends on

- [Exact Bayesian-network inference is NP-hard](../../probabilistic-graphical-models/exact-bayesian-network-inference-is-np-hard.md)
- [Induced width of an ordering](../../probabilistic-graphical-models/induced-width-of-an-ordering.md)

## Sources

- J. D. Park, A. Darwiche, *Complexity results and approximation strategies for MAP explanations*, Journal of Artificial Intelligence Research 21:101-133, 2004. Section 3 (complexity results). <https://doi.org/10.1613/jair.1236>
