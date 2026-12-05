# The cellular prolongation universal property

For $Y\in\mathcal C_{\mathcal E}$ and every orthogonal $J$-spectrum $Z$, the unit gives a natural bijection $\operatorname{Nat}_J(P_{\mathrm{cell}}Y,Z)\cong\operatorname{Nat}_J(Y,U_\phi Z)$. It makes $P_{\mathrm{cell}}Y$ independent of its presentation up to canonical isomorphism and defines $P_{\mathrm{cell}}$ on all maps between objects of $\mathcal C_{\mathcal E}$.

## Proof sketch

The free mapping-set bijection holds on each generator. Mapping out of the successive pushouts gives the corresponding compatible mapping pairs, and mapping out of the sequential union gives their inverse limit of sets. Induction proves the displayed bijection. Two presentations give objects representing the same mapping functor; the unique maps corresponding to the two units are inverse because their composites correspond to the original units. For a map $Y\to Y'$, use the unique map corresponding to its composite with $\eta_{Y'}$; uniqueness proves identity and composition laws. No adjunction between $\mathcal C_{\mathcal E}$ and all quotient spectra is asserted, since $U_\phi Z$ need not belong to the cellular subcategory.

## Depends on

- [Fixed-representation prolongation on closed free presentations](cellular-fixed-representation-prolongation.md)

## Proof depends on

- [Prolongation of a represented normal-fixed diagram](free-fixed-representation-prolongation.md)
- [Closed cell colimits of Thom diagram spaces](closed-thom-diagram-colimits.md)

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, Model categories of diagram spectra, Proceedings of the London Mathematical Society (3) 82 (2001), 441–512 — [checked source](https://www.math.uni-bonn.de/~schwede/MMSS.pdf), Proposition3.2 p450; §23 pp508–509, represented evaluation and prolongation universal property.
- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), proof of V Proposition4.5 p78.
