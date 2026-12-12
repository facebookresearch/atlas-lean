# Groth–Sahai non-interactive proofs for bilinear groups

Groth and Sahai gave efficient non-interactive witness-indistinguishable and zero-knowledge proofs for satisfiability of systems of equations over bilinear groups, under standard assumptions and without reductions to circuit satisfiability.

**Theorem (Groth–Sahai, 2012).** Consider bilinear groups $(G_1, G_2, G_T, e)$ and systems of equations over them in typed variables: pairing-product equations $\prod_i e(A_i, Y_i) \prod_j e(X_j, B_j) \prod_{i,j} e(X_j, Y_i)^{\gamma_{ij}} = t_T$ with variables $X_j \in G_1$, $Y_i \in G_2$, multi-scalar multiplication equations in $G_1$ or $G_2$ with variables in the group and in $\mathbb{Z}_n$, and quadratic equations in $\mathbb{Z}_n$, where $n$ is the group order. There are three separate instantiations: (i) composite-order symmetric groups of order $n = pq$ under the subgroup decision assumption; (ii) prime-order asymmetric groups under the symmetric external Diffie–Hellman assumption; (iii) prime-order symmetric groups under the decision linear assumption. In each instantiation there are two computationally indistinguishable distributions of common reference strings: on binding strings the proofs are perfectly sound (and the witness can be extracted for group-element variables using a trapdoor); on hiding strings they are perfectly witness indistinguishable. For every system of equations of the three types there is a non-interactive witness-indistinguishable proof whose length is a constant number of group elements per variable and per equation, independent of the number of terms in an equation, with a common reference string of a constant number of group elements. These proofs are also zero knowledge for multi-scalar multiplication equations and quadratic equations, and for pairing-product equations whose target $t_T$ is the identity, or more generally a product of pairings of public constants that the simulator can open; for pairing-product equations with an arbitrary target no zero-knowledge simulation is claimed.

## Expansion

Variables are committed with homomorphic commitments built from modules over the group order, with the binding and hiding modes given by the choice of commitment keys. Each equation is proved by a small set of group elements that, combined with the commitments through the bilinear map, show that the committed values satisfy the equation; perfect soundness on binding keys comes from projecting commitments to the subgroup or subspace in which they bind, and perfect witness indistinguishability on hiding keys from the fact that all openings are equally likely and the proof is uniformly distributed given the commitments. Zero knowledge uses a simulation trapdoor for the hiding keys that allows opening commitments to arbitrary values; this works when the target can be produced with known exponents, which explains the restriction on pairing-product targets.

Key unstated prerequisites needed before this node is ready for formalization:

- Bilinear groups of composite and prime order, and the subgroup decision, SXDH and decision linear assumptions.
- Homomorphic commitments over modules with binding and hiding key distributions.
- Non-interactive witness indistinguishability and zero knowledge for typed equation systems.

## Depends on

- [Zero-knowledge interactive proofs](../zero-knowledge-interactive-proofs.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [Pairing-based assumptions: BDH and t-SDH](../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- J. Groth and A. Sahai, "Efficient Noninteractive Proof Systems for Bilinear Groups", SIAM J. Comput. 41(5) (2012), 1193–1232, [https://doi.org/10.1137/080725386](https://doi.org/10.1137/080725386) (the main theorems for the three instantiations (subgroup decision, SXDH, decision linear) and the zero-knowledge theorems with their restrictions on pairing-product targets).
