# Giusti-Itskov no-go theorem for one-layer feedforward networks

Codes produced by one layer of threshold neurons from linear feedforward input are realized by convex, relatively open sets, intersections of the input region with open half-spaces, so they have no local obstructions; codes with local obstructions cannot come from a single feedforward layer.

Let the inputs to a layer range over a convex set $X \subseteq \mathbb{R}^m_{\ge 0}$ of presynaptic activity vectors (the source takes $X = \mathbb{R}^m_{\ge 0}$), and let $n$ output neurons fire according to $c(x) = \{i : \langle w_i, x \rangle > \theta_i\}$ for weight vectors $w_i \in \mathbb{R}^m$ and thresholds $\theta_i \in \mathbb{R}$. The feedforward code is $\mathcal C = \{c(x) : x \in X\}$. A local obstruction is a face $\sigma$ of the simplicial complex $\Delta(\mathcal C)$, not in $\mathcal C$, whose link is not contractible.

**Theorem (Giusti and Itskov, 2014).** Under the hypotheses above, every feedforward code is realized in $X$ by the sets $U_i = \{x \in X : \langle w_i, x\rangle > \theta_i\}$, which are convex and relatively open in $X$ (intersections of $X$ with open half-spaces, not cones in general), and hence has no local obstructions:

$$
\mathcal C \text{ feedforward} \implies \operatorname{lk}_{\Delta(\mathcal C)}(\sigma) \text{ is contractible for every } \sigma \in \Delta(\mathcal C) \setminus \mathcal C ;
$$

consequently a code with a local obstruction, as can arise for place fields with non-convex shapes, cannot be the output of a single feedforward layer, whatever the input code.

## Depends on

None.

## Proof depends on

- [Convex and good-cover neural codes](../../../../Combinatorics/polytopes-simplicial-complexes/convex-and-good-cover-neural-codes/convex-and-good-cover-codes.md)
- [Nerve theorem for good covers](../../../../Topology/algebraic-topology/topological-data-analysis/persistence-stability-and-filtrations/nerve-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Feedforward codes from threshold units with linear input weights.
2. Realization of feedforward codes by open convex polyhedral pieces of the input cone.
3. Absence of local obstructions and the no-go corollary.

## Sources

- [C. Giusti and V. Itskov, *A no-go theorem for one-layer feedforward networks*, Neural Comput. 26 (2014), 2527-2540](https://doi.org/10.1162/NECO_a_00657)
