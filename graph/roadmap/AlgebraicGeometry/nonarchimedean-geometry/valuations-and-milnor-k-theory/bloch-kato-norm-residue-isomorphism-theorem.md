# Bloch–Kato norm-residue isomorphism theorem (Voevodsky–Rost theorem)

For every field $F$, every prime $\ell \neq \operatorname{char}(F)$, and every integer $n \ge 0$, the Galois symbol $h_{F, \ell}^n : K_n^M(F)/\ell K_n^M(F) \xrightarrow{\sim} H^n(G_F, \mu_\ell^{\otimes n})$ is an isomorphism.

Let $F$ be an arbitrary field, let $\ell$ be a prime with $\ell \neq \operatorname{char}(F)$ (more generally, any integer $m \ge 1$ invertible in $F$), and let $n \ge 0$ be an integer.

**Theorem (Voevodsky–Rost; Bloch–Kato Conjecture).** The norm-residue (Galois symbol) homomorphism

$$h_{F, \ell}^n : K_n^M(F) / \ell K_n^M(F) \xrightarrow{\;\sim\;} H^n(G_F, \mu_\ell^{\otimes n})$$

is an isomorphism of $\mathbb{F}_\ell$-vector spaces (and likewise modulo $m$ for all $m$ invertible in $F$). For $\ell = 2$ this is Milnor's conjecture (proved by Voevodsky, 2003); for $n = 1$ it is Kummer theory; for $n = 2$ it is the Merkurjev–Suslin theorem.

Equivalently, the mod-$\ell$ Galois cohomology ring $H^*(G_F, \mu_\ell^{\otimes *})$ is generated in degree $1$ by Kummer classes with all relations generated in degree $2$ by the Steinberg relations—a foundational input for recovering valuations from pro-$\ell$ Galois quotients.

## Depends on

- [Galois symbol (norm-residue homomorphism) $K_n^M(F)/m \to H^n(G_F, \mu_m^{\otimes n})$](galois-symbol-and-norm-residue-homomorphism.md)
- [Merkurjev–Suslin theorem ($n = 2$ norm-residue isomorphism)](merkurjev-suslin-theorem.md)
- [Cohomological dimension of a field and the multiplicative group](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/cohomological-dimension-of-fields.md)

## Proof depends on

- [Bass–Tate–Kato norm (transfer) map in Milnor $K$-theory](bass-tate-transfer-map-in-milnor-k-theory.md)
- [Merkurjev–Suslin theorem ($n = 2$ norm-residue isomorphism)](merkurjev-suslin-theorem.md)

## Expansion

Expand into the Voevodsky–Rost motivic architecture: (1) Suslin–Voevodsky identification $H_{\mathcal{M}}^{n, n}(F, \mathbb{Z}) \cong K_n^M(F)$ and equivalence of Bloch–Kato with the Beilinson–Lichtenbaum conjecture comparing motivic and étale cohomology in weight $\le n$; (2) construction of Rost norm varieties $X_{\underline{a}}$ splitting pure symbols $\underline{a} \in K_n^M(F)/\ell$ and Rost's degree formula; (3) Voevodsky's motivic Steenrod operations $Q_i$, Margolis homology of the Čech simplicial scheme $\mathfrak{X}_{\underline{a}}$, and construction of Rost motives $M_{\underline{a}}$; (4) Hilbert's Theorem 90 for weight-$n$ motivic cohomology (H90$(n, \ell)$) via induction on $n$ and Suslin–Joukhovitski–Weibel patching.

## Sources

- Vladimir Voevodsky, *Motivic cohomology with $\mathbf{Z}/2$-coefficients*, Publications Mathématiques de l'IHÉS 98 (2003), 59–104 ([doi:10.1007/s10240-003-0010-6](https://doi.org/10.1007/s10240-003-0010-6)), Theorem 7.4 and Corollary 7.5 (case $\ell = 2$), pp. 96–101.
- Vladimir Voevodsky, *On motivic cohomology with $\mathbf{Z}/l$-coefficients*, Annals of Mathematics 174 (2011), no. 1, 401–438 ([doi:10.4007/annals.2011.174.1.11](https://doi.org/10.4007/annals.2011.174.1.11)), Theorem 6.16, pp. 431–435.
- Charles A. Weibel, *The norm residue isomorphism theorem*, Journal of Topology 2 (2009), no. 2, 346–372 ([doi:10.1112/jtopol/jtp013](https://doi.org/10.1112/jtopol/jtp013)), Theorem A and Sections 2–6, pp. 346–368.
