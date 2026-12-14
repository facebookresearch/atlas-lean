# Valence masking in sequential graph generation

A generator that builds a molecular graph edge by edge restricts each step by a mask: an edge or a bond order whose indicator is zero is never sampled. The published label mask does not bound the order; the two-sided restriction below, an original correction of the printed label mask, does.

Let a sequential generator hold, at step $t$, a partial graph on typed nodes, where node $v$ has explicit degree $b_v$, budget $b^{*}_v = \nu(\mathrm{type}(v))$ and may be *closed*, meaning no further edge is attached to it. The source prints the neighbour mask

$$
M^{(t)}_{v,u} = \mathbb{1}(b_v < b^{*}_v) \cdot \mathbb{1}(b_u < b^{*}_u) \cdot \mathbb{1}(\text{no edge } v\text{--}u \text{ exists}) \cdot \mathbb{1}(v \neq u) \cdot \mathbb{1}(u \text{ is not closed})
$$

and the label mask

$$
m^{(t)}_{v,u,\ell} = M^{(t)}_{v,u} \cdot \mathbb{1}(b^{*}_u - b_u \le \ell) , \qquad \ell \in \{1,2,3\} ,
$$

each applied to its own softmax, so that the neighbour choice and the order choice are normalized separately; the stop option is never masked.

**Two-sided restriction.** Replace the label mask by

$$
\widehat{m}^{(t)}_{v,u,\ell} = M^{(t)}_{v,u} \cdot \mathbb{1}\big(\ell \le \min(b^{*}_v - b_v,\; b^{*}_u - b_u)\big) .
$$

A *run* applies steps that either add an edge $v$–$u$ of order $\ell$ allowed by $M^{(t)}$ and $\widehat m^{(t)}$, or stop at the current node and close it. A partial graph is *$\nu$-admissible* if $b_v \le b^*_v$ for every node $v$ (see [molecular graphs under valence constraints](molecular-graphs-under-valence-constraints.md)). Then:

1. a starting state has a $\nu$-admissible graph if and only if every state reachable from it by a run, including the state itself, has a $\nu$-admissible graph; this applies to any admissible seed, in particular to a typed node set with no edges;
2. every neighbour $u$ that passes $M^{(t)}_{v,u}$ admits a single bond, $\ell = 1$, under $\widehat m^{(t)}$;
3. there is no infinite run.

## Sources

- Qi Liu, Miltiadis Allamanis, Marc Brockschmidt and Alexander L. Gaunt, *Constrained Graph Variational Autoencoders for Molecule Design*, Advances in Neural Information Processing Systems 31 (2018), Section 3 for the seeded generation with separately normalized masked softmaxes, and Section 5.2, “Valency masking”, for both printed masks and the hydrogen-saturation convention. arXiv:[1805.09076v2](https://arxiv.org/abs/1805.09076v2). The two-sided restriction is not in the source; it corrects the printed label mask, whose target inequality has the opposite direction and does not constrain the source residual.
