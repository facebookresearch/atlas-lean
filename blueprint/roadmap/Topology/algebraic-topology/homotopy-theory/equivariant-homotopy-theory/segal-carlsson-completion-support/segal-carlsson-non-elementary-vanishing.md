# Carlsson’s non-elementary p-group vanishing

Let $G$ be a non-elementary-abelian finite $p$-group and suppose that $\mathrm{SC}(L)$ holds for every $p$-group $L$ of order less than $|G|$. There is a representation $V$ with $V^G=0$ such that for each $Y\in\{EG_+,\widetilde{E G}\}$ and every $j\in\mathbb Z$,

$$
\lim_m\left([\Sigma^j\Sigma_G^\infty S^{mV},\Sigma_G^\infty Y]_G\right)^\wedge_p=0.
$$

The transition maps are restriction along $S^{mV}\to S^{(m+1)V}$; the completion is taken before the inverse limit. The fixed-point-free condition means $V^G=0$, not that the action off the origin is free.

## Proof sketch

Use the reduced regular complex representation. For the $EG_+$ term, the transfer identifies the representation-sphere mapping tower with a tower of Thom spectra, and the nilpotent top Chern class gives the required vanishing in Carlsson’s inverse-system Adams argument. For the $\widetilde{E G}$ term, the $S$-functor and proper-subgroup filtration use the smaller-group hypothesis. The cofibration $EG_+\to S^0\to\widetilde{E G}$ then gives the corresponding completed sphere-term vanishing.

## Depends on

- [The graded Segal completion comparison](segal-burnside-completion-comparison.md)
- [Representation spheres](../finite-group-foundations/group-spaces-and-cells/representation-sphere.md)
- [The isotropy-separation cofiber](../fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/isotropy-separation-cofiber.md)

## Sources

- Gunnar Carlsson, Equivariant stable homotopy and Segal’s Burnside ring conjecture, Annals of Mathematics 120 (1984), 189–224 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/carlsson-ocr.pdf), §I, definition of the completed mapping groups and Theorem B, pp. 197–198; proofs in §§III–VI.
