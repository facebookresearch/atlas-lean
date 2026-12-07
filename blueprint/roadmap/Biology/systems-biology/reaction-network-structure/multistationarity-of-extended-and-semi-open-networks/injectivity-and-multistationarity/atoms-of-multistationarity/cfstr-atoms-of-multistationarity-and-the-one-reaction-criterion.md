# CFSTR atoms of multistationarity and the bimolecular two-reaction classification

**Definitions.** A *continuous-flow stirred-tank reactor* (CFSTR) is a reaction network containing every outflow reaction $X_i \to 0$; it is *fully open* if it also contains every inflow $0 \to X_i$. A fully open CFSTR is a *CFSTR atom of multistationarity* if it admits multiple nondegenerate positive mass-action steady states and is minimal with respect to the embedded-network relation among fully open CFSTRs with this property. In the count below (Section 6 and Algorithm 6.4 of the source), *bimolecular* means that every complex has at most two molecules, and a *two-reaction* fully open CFSTR consists of the inflows and outflows of its species together with non-flow reactions forming two reversible pairs (for the $386$), one reversible pair and one irreversible reaction, or two irreversible reactions; reactions such as $0 \rightleftharpoons 2A$ or $0 \rightleftharpoons A + B$ count as non-flow. Networks are counted up to relabeling of the species, and networks with a trivial reaction (reactant equal to product), with a repeated reaction, or decoupled (such as $A \rightleftharpoons 2A$ together with $B \rightleftharpoons 2B$) are excluded.

**Theorem.**

1. *(Atoms characterize multistationarity.)* A fully open CFSTR possesses a CFSTR atom of multistationarity (as an embedded network) if and only if it admits multiple nondegenerate positive mass-action steady states.
2. *(Bimolecular two-reaction atoms.)* Of the $386$ reversible, bimolecular, two-reaction fully open CFSTRs, exactly $35$ admit multiple positive mass-action steady states; each of these admits multiple nondegenerate ones and contains a unique minimal multistationary subnetwork, and under the embedded-network relation these $35$ subnetworks have $11$ minimal elements, which are the bimolecular two-reaction CFSTR atoms of multistationarity.
3. *(Classification.)* A bimolecular, two-reaction fully open CFSTR admits multiple nondegenerate positive mass-action steady states if and only if it contains one of the $35$ minimal subnetworks as a sub-CFSTR, if and only if it contains one of the $11$ atoms as an embedded network. A fully open CFSTR with any number of reactions, not necessarily bimolecular, that contains one of the $35$ as a sub-CFSTR or one of the $11$ atoms as an embedded network admits multiple nondegenerate positive mass-action steady states.

The one-reaction atoms, and the arithmetic criterion for multistationarity of a fully open network with one non-flow reaction, are on [Multistationarity of fully open networks with one non-flow reaction](../multistationarity-of-fully-open-networks/one-reaction-fully-open-networks-mss-criterion.md).

## Depends on

- [Lifting multistationarity from subnetworks and embedded networks](lifting-multistationarity-from-subnetworks-and-embedded-networks.md)
- [One-reaction fully open networks: MSS criterion](../multistationarity-of-fully-open-networks/one-reaction-fully-open-networks-mss-criterion.md)
- [One-reaction CFSTR atoms of multistationarity](../multistationarity-of-fully-open-networks/one-reaction-cfstr-atoms-of-multistationarity.md)
- [Embedded atom reactions imply multistationarity](../multistationarity-of-fully-open-networks/embedded-atom-reactions-imply-multistationarity.md)
- [Mass-action vector field](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/mass-action-field.md)

## Expansion

Every multistationary fully open CFSTR has a minimal multistationary embedded CFSTR because the embedded-network order is well-founded, and conversely any atom it contains lifts back by the embedded-network lifting theorem; this gives part 1. The two-reaction classification is a finite enumeration of the $386$ networks, each settled either by the Jacobian Criterion (all $142$ networks whose species have total molecularity at most $2$, and $102$ more) or by the Chemical Reaction Network Toolbox (deficiency theory: $35$ multistationary with explicit steady states, $107$ not); the irreversible versions follow by Corollary 3.5 and Toolbox runs on the $35 \times 8 = 280$ subnetworks (Section 7); part 3 then follows from parts 1 and 2 and the lifting theorems.

## Sources

- Badal Joshi and Anne Shiu, "Atoms of multistationarity in chemical reaction networks", Journal of Mathematical Chemistry (2012), <https://doi.org/10.1007/s10910-012-0072-0>; numbering as in arXiv:1108.5238: Definition 5.1, Corollary 5.2, Theorem 7.1 and Corollary 7.2.
