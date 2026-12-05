# The graded Segal completion comparison

Let $G$ be a finite group, $EG$ a free contractible $G$-CW complex with finite skeleta $EG^{(k)}$, and $S_G$ the genuine $G$-sphere spectrum. Use reduced integer-graded stable cohomotopy $	ilde\pi_G^d(Y)=[\Sigma_G^\infty Y,\Sigma^d S_G]_G$ on based spaces. The comparison in degree $d\in\mathbb Z$ is

$$
\alpha_G^d:\tilde\pi_G^d(S^0)\longrightarrow \lim_k\tilde\pi_G^d(EG^{(k)}_+),
$$

induced by the maps $EG^{(k)}_+\to S^0$ sending $EG^{(k)}$ to the non-basepoint. Write $I(G)=\ker(A(G)\xrightarrow{|{-}|}\mathbb Z)$ for the cardinality augmentation ideal of the Burnside ring $A(G)=\tilde\pi_G^0(S^0)$. The Segal completion assertion $\mathrm{SC}(G)$ says that for every $d$ the induced map

$$
\widehat\alpha_G^d:\lim_r\frac{\tilde\pi_G^d(S^0)}{I(G)^r\tilde\pi_G^d(S^0)}\longrightarrow \lim_k\tilde\pi_G^d(EG^{(k)}_+)
$$

is an isomorphism. The left limit is ordinary $I(G)$-adic module completion in each degree, and the right limit is the skeletal inverse limit.

## Construction

On the free skeleta, equivariant stable cohomotopy identifies with ordinary stable cohomotopy of the based quotients. The restricted augmentation ideal lies in positive skeletal filtration, so its $(k+1)$st power acts trivially on the $k$-skeleton. The stage maps therefore factor through the corresponding quotients on the left and give the completed comparison. Degree zero recovers the Burnside-ring form; the assertion uses all integer degrees.

## Depends on

- [The Burnside ring is degree zero of the genuine sphere](../fixed-points-and-burnside-rings/burnside-and-splittings/burnside-ring-equivariant-sphere-identification.md)
- [Genuine suspension spectra](../finite-group-foundations/group-spaces-and-cells/equivariant-suspension-spectrum.md)
- [Genuine spectra for a finite group](../finite-group-foundations/group-spaces-and-cells/genuine-finite-g-spectrum.md)
- [Classifying spaces for families of subgroups](../fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/classifying-g-space-for-family.md)

## Sources

- Gunnar Carlsson, Equivariant stable homotopy and Segal’s Burnside ring conjecture, Annals of Mathematics 120 (1984), 189–224 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/carlsson-ocr.pdf), Proposition I.4(a), Theorem I.11 and Conjecture I.12, pp. 193–196.
- J. P. May and J. E. McClure, A reduction of the Segal conjecture, Canadian Mathematical Society Conference Proceedings 2, Part 2 (1982), 209–222 — [published edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/May-McClure-ocr.pdf), §2, Lemma 12 and the skeletal-filtration argument after Proposition 14, pp. 217–218.
