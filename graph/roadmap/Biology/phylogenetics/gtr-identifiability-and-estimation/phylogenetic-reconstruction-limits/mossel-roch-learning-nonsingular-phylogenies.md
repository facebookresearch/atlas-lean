# Mossel-Roch polynomial-time learning of nonsingular phylogenies and HMMs

Markov models on unknown binary trees whose edge matrices have determinants bounded away from zero and from one in absolute value, and whose vertex marginals are uniformly positive, can be learned from polynomially many samples in polynomial time, for each fixed number of states.

Let $T$ be an unknown binary tree with $n$ leaves carrying a Markov model on a fixed number $k$ of states such that, as in Definition 1 of the source, the marginal distribution at every vertex has all entries at least $\pi_{\min}>0$ and every edge transition matrix $M_e$ satisfies $\delta\le\lvert\det M_e\rvert\le1-\delta$ for some $\delta\in(0,\tfrac12)$. Samples are i.i.d. leaf configurations. Fix accuracy $\varepsilon>0$ and failure probability $\eta>0$.

**Theorem (Mossel–Roch, 2006).** Under the hypotheses above (Theorem 1 of the source) there is an algorithm that, with probability at least $1-\eta$, outputs a tree Markov model whose leaf distribution is within $\varepsilon$ of the true one in total variation, using a number of samples and a running time polynomial in $n$, $1/\varepsilon$, $1/\eta$ and $1/\delta$ for fixed $k$ and $\pi_{\min}$:

$$
\lVert \widehat P-P\rVert_{\mathrm{TV}}\le\varepsilon\ \text{with probability}\ \ge1-\eta,\qquad \text{samples, time}=\mathrm{poly}\big(n,\varepsilon^{-1},\eta^{-1},\delta^{-1}\big)\ \ (k,\pi_{\min}\ \text{fixed}).
$$

The upper bound $\lvert\det M_e\rvert\le1-\delta$ keeps edges away from permutation matrices, which is needed when the topology is unknown; the source notes that it can be dropped when the topology is known.

## Depends on

None.

## Proof depends on

- [Full identifiability of the general Markov model](../../phylogenetic-invariants/general-markov-identifiability/identifiable-of-reconstructible-from-row.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Nonsingularity conditions on Markov models on trees and HMMs.
2. Spectral recovery of transition matrices from three-way leaf marginals (eigenvector method).
3. Polynomial sample and time bounds; hardness for singular models via parity.

## Sources

- [E. Mossel and S. Roch, *Learning nonsingular phylogenies and hidden Markov models*, The Annals of Applied Probability (2006)](https://doi.org/10.1214/105051606000000024)
