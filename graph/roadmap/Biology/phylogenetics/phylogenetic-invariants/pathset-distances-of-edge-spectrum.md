# Pathset distances in the transformed edge-length spectrum

Let $T$ and $Q_T$ satisfy the hypotheses of the K3ST edge-length spectrum definition. Write $[n]=\{1,\ldots,n\}$ and define the real matrix $H_n$ by $(H_n)_{A,B}=(-1)^{|A\cap B|}$ for $A,B\subseteq[n]$. Let $\Pi_A$ and $\Pi_B$ be the pathsets of $A$ and $B$, and let $\triangle$ denote symmetric difference. Then

$$
(H_n Q_T H_n)_{A,B}=-2\left(\sum_{e_C\in\Pi_A}(Q_T)_{C,\varnothing}+\sum_{e_C\in\Pi_B}(Q_T)_{\varnothing,C}+\sum_{e_C\in\Pi_A\triangle\Pi_B}(Q_T)_{C,C}\right).
$$

The three sums are the total edge weights of types $\alpha$, $\beta$, and $\gamma$ on the indicated edge sets, respectively; an empty sum is zero.

## Depends on

- [The sparse K3ST edge-length spectrum](k3st-edge-length-spectrum.md)
- [The pathset of a subset of leaves](leaf-parity-pathset.md)

## Proof depends on

None.

## Sources

- M. D. Hendy and S. Snir, “Hadamard conjugation for the Kimura 3ST model: combinatorial proof using path sets,” IEEE/ACM Transactions on Computational Biology and Bioinformatics 5 (2008), 461–471, doi:10.1109/TCBB.2007.70227; arXiv:q-bio/0505055v2, Section 4, equation (5), p. 14, and Section 5, proof of Theorem 7, matrix-entry expansion on p. 16 before the substitution-type labels are inserted.
