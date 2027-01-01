# The characteristic-zero lift of a surjective mod-three representation

Let $A=\mathbb Z[\sqrt{-2}]$, let $r\colon A\to\mathbb F_3$ be the ring homomorphism with $r(\sqrt{-2})=-1$, and let $\Psi\colon\mathrm{GL}_2(\mathbb F_3)\to\mathrm{GL}_2(A)$ be a group homomorphism whose reduction by $r$ is the identity, for instance the [explicit one](explicit-section-of-reduction-modulo-three.md).

1. $\det\Psi(g)$ is $1$ if $\det g=1$ and $-1$ if $\det g=-1$. The trace of $\Psi(g)$ does not depend on the choice of $\Psi$: it is $\pm2$ for $g=\pm1$, and for the other $g$ it is

    $$
    \operatorname{tr}\Psi(g)=\begin{cases}0,&\operatorname{tr}g=0,\\ \pm1,&\operatorname{tr}g=\pm1,\ \det g=1,\\ \mp\sqrt{-2},&\operatorname{tr}g=\pm1,\ \det g=-1.\end{cases}
    $$

2. Let $\rho\colon\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\to\mathrm{GL}_2(\mathbb F_3)$ be a continuous surjective homomorphism whose determinant is the mod-three cyclotomic character, let $\iota\colon A\to\mathbb C$ be a ring homomorphism, and let $\tilde\rho=\iota\circ\Psi\circ\rho\colon\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)\to\mathrm{GL}_2(\mathbb C)$. Then $\tilde\rho$ is continuous and irreducible. Its image is isomorphic to $\mathrm{GL}_2(\mathbb F_3)$, a solvable group of order $48$, and the image in $\mathrm{PGL}_2(\mathbb C)$ is isomorphic to the symmetric group $S_4$. The determinant of $\tilde\rho(\sigma)$ is $1$ if $\sigma$ fixes $\sqrt{-3}$ and $-1$ if not. In particular $\tilde\rho$ is odd: complex conjugations have determinant $-1$.

So $\tilde\rho$ is an odd irreducible two-dimensional Artin representation of octahedral type, whose traces are known from the traces and determinants of $\rho$ alone, up to the elements with $\rho(\sigma)=\pm1$.

## Depends on

- [A section of reduction for two-by-two matrices over the field of three elements](explicit-section-of-reduction-modulo-three.md)

## Proof depends on

- [Cayley–Hamilton identity for $2 \times 2$ matrices](../../../../LinearAlgebra/determinants-and-matrix-identities/commutators-and-small-matrix-identities/mul-self-eq-trace-smul-sub-det-smul-one.md)
- [Maschke's theorem](../../../../RepresentationTheory/finite-group-representations/maschke-s-theorem/maschke-decomposition.md)
- [Order of $\mathrm{PGL}_2$ over a finite field](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/card-proj-gen-lin-group-fin-two.md)
- [Symmetric groups on at most four points are solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/solvability-of-symmetric-and-alternating-groups/symmetric-groups-on-at-most-four-points-are-solvable.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)
- [An extension of solvable groups is solvable](../../../../GroupTheory/soluble-finite-groups/derived-series-and-solvability/an-extension-of-solvable-groups-is-solvable.md)

## Expansion

A good expansion gives one page to the determinant and the traces of $\Psi$, through the relation between the traces of a matrix and of its square, and one to the properties of $\tilde\rho$.

## Sources

- The statement is derived here.
