# Mossel's phase transition in phylogeny at the Kesten-Stigum bound

For the two-state symmetric model on balanced binary trees with flip probability $p$, recovering the topology needs only logarithmically many characters when $2(1-2p)^2>1$ (short edges), but polynomially many for every method when $2(1-2p)^2<1$ (long edges).

Let $T_h$ be the complete binary tree of depth $h$ with $n=2^h$ leaves, labelled by an unknown bijection with a fixed leaf set. Under the Cavender–Farris–Neyman model every edge flips a uniform root state in $\{-1,+1\}$ independently with the same probability $p\in(0,\tfrac12)$, and $k$ independent characters (leaf colourings) are observed. Put $\theta=1-2p$.

**Theorem (Mossel, 2003).** Under the hypotheses above: if $2\theta^2>1$ there is $C=C(p)$ and a polynomial-time method recovering the leaf-labelled topology with probability tending to $1$ from $k\ge C\log n$ characters; if $2\theta^2<1$ there is $c=c(p)>0$ such that every method that recovers the topology with probability bounded away from $0$ for all leaf labellings requires $k\ge n^{c}$ for all large $n$:

$$
2(1-2p)^2>1\ \implies\ k=O(\log n)\ \text{suffices},\qquad 2(1-2p)^2<1\ \implies\ k=n^{\Omega(1)}\ \text{is necessary}.
$$

The threshold $2\theta^2=1$ is the Kesten–Stigum reconstruction threshold of the binary symmetric channel on the binary tree. The lower bound applies to every reconstruction method, in contrast with sequence-length upper bounds for maximum likelihood; the upper bound uses recursive reconstruction of ancestral states.

## Depends on

- [Kesten Stigum Threshold](../../likelihood-and-parsimony/models-estimators-and-characters-on-trees/sequence-length-requirement-of-maximum-likelihood/kesten-stigum-threshold.md)

## Proof depends on

- [The Kesten–Stigum theorem](../../../../Probability/branching-processes/galton-watson-process/kesten-stigum-theorem.md)
- [Evans-Kenyon-Peres-Schulman theorem on broadcasting on trees](evans-kenyon-peres-schulman-tree-broadcasting.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. CFN model on balanced binary trees and the root-reconstruction problem for the binary symmetric channel.
2. Case 2(1-2p)^2>1: recursive majority reconstruction of ancestral states and short-quartet tests give O(log n) characters.
3. Case 2(1-2p)^2<1: decay of information about deep vertices forces n^c characters for every estimator on balanced trees.

## Sources

- [E. Mossel, *Phase transitions in phylogeny*, Transactions of the American Mathematical Society (2003)](https://doi.org/10.1090/s0002-9947-03-03382-8)
