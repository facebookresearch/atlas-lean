# Strict invariance of motivic cohomology sheaves with transfers

Let $k$ be a perfect field and $F$ a homotopy-invariant presheaf of abelian
groups with finite transfers on $\mathrm{Sm}/k$. Homotopy invariance means
that for the projection $p_X:X\times_k\mathbb A^1_k\to X$, the pullback
$p_X^*:F(X)\to F(X\times_k\mathbb A^1_k)$ is an isomorphism. Its Nisnevich
sheafification $a_{\mathrm{Nis}}F$ carries the induced transfers and is
homotopy invariant. Moreover, for every $i\geq 0$ the map

$$
p_X^*:H^i_{\mathrm{Nis}}(X,a_{\mathrm{Nis}}F)
\longrightarrow H^i_{\mathrm{Nis}}(X\times_k\mathbb A^1_k,a_{\mathrm{Nis}}F)
$$

is an isomorphism. In particular this applies to the coefficient sheaves
$a_{\mathrm{Nis}}H^j(C_*P)$ of the Suslin complex of a presheaf with
transfers $P$. Here $C_nP(X)=P(X\times_k\Delta^n_k)$, with the alternating
face differential, and $C_nP$ is placed in cochain degree $-n$. The
coefficient sheaf is the sheafification of the presheaf cohomology, not the
presheaf of motivic hypercohomology of $C_*P$.

## Proof sketch

The Suslin chain homotopy gives homotopy invariance of the presheaf
cohomology (Corollary 2.19). Theorem 13.1 supplies the transfers on the
ordinary Nisnevich sheafification, and Theorem 22.3 is the degree-zero
case of invariance. Lemma 13.4 supplies transfers on the cohomology
presheaves. For the positive degrees, Theorem 24.1 applies Leray to $p_X$;
Theorem 24.2 supplies the higher direct-image vanishing on henselian local
bases needed in the induction.

## Depends on

- [The Nisnevich site of smooth schemes](../../motivic-spaces-and-spectra/motivic-spaces-and-localization/nisnevich-site-of-smooth-schemes.md)
- [Finite correspondence category laws](../../../not-yet-classified/finite-transfers/finite-correspondence-category-laws.md)
- [Motivic standard schemes](../../../not-yet-classified/finite-transfers/motivic-standard-schemes.md)
- [Strictly A1-invariant Nisnevich sheaves](../../orientations-and-slices/orientations-and-cobordism/strictly-a1-invariant-sheaf.md)

## Proof depends on

- [Finite transfer sheafification](../../../not-yet-classified/finite-transfers/finite-transfer-sheafification.md)

## Sources

- C. Mazza, V. Voevodsky, and C. A. Weibel, [*Lecture Notes on Motivic Cohomology*](https://www.claymath.org/library/monographs/cmim02c.pdf), Clay Mathematics Monographs 2, AMS, 2006, Corollary 2.19 (the Suslin homotopy), Theorem 13.1 and Lemma 13.4 (transfers), Theorem 13.8, Theorem 22.3, and Theorems 24.1–24.2 (Leray and henselian-local vanishing).
