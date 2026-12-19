# The ideal $\mathfrak{U}$ of the Hecke algebra attached to an eigenform

Let $\mathfrak{T} = \mathfrak{R} \oplus \mathfrak{S}$, $\mathfrak{S} = \mathfrak{K}_1 \oplus \dots \oplus \mathfrak{K}_r$, be the
[decomposition of the Hecke algebra](decomposition-of-the-hecke-algebra.md) of the Jacobian $J$ of the modular curve of
a group $\Gamma$ of level $N$, and let $\rho \colon \mathfrak{T} \to K$ be the
[homomorphism onto the field of a normalized common eigenfunction $f$](homomorphism-of-the-hecke-algebra-onto-the-coefficient-field.md).
After renumbering the $\mathfrak{K}_i$, $\rho$ maps $\mathfrak{K}_1$ isomorphically onto $K$; let
$\rho' \colon K \to \mathfrak{K}_1$ be the inverse isomorphism and

$$\mathfrak{U} = \mathfrak{K}_2 + \dots + \mathfrak{K}_r + \mathfrak{R}.$$

Then $\mathfrak{U}$ is the kernel of $\rho$; in particular $\mathfrak{U}$ is an ideal of $\mathfrak{T}$, and
$t - \rho'(\rho(t)) \in \mathfrak{U}$ for every $t \in \mathfrak{T}$, so that $\xi_n - \rho'(a_n) \in \mathfrak{U}$ for all $n$ and
$1 - \rho'(1) \in \mathfrak{U}$.

Shimura states that $\mathfrak{U}$ is an ideal and that $\xi_n - \rho'(a_n) \in \mathfrak{U}$; the identification of
$\mathfrak{U}$ with the kernel of $\rho$ is the argument behind both.

## Depends on

- [Decomposition of the Hecke algebra of the modular Jacobian](decomposition-of-the-hecke-algebra.md)
- [Homomorphism of the Hecke algebra onto the field of an eigenform](homomorphism-of-the-hecke-algebra-onto-the-coefficient-field.md)

## Proof depends on

- [Decomposition of the Hecke algebra of the modular Jacobian](decomposition-of-the-hecke-algebra.md)
- [Homomorphism of the Hecke algebra onto the field of an eigenform](homomorphism-of-the-hecke-algebra-onto-the-coefficient-field.md)
- [A finite-dimensional algebra over a field is Artinian](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/finite-dimensional-algebra-artinian.md), for the finite-dimensional algebra $\mathfrak{T}$
- [The Jacobson radical of an Artinian ring is nilpotent](../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md), for the vanishing of $\rho$ on $\mathfrak{R}$, a nilpotent ideal of the finite-dimensional algebra $\mathfrak{T}$
- [Surjections from a finite product of fields are coordinate restrictions up to isomorphism](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/exists-alg-equiv-restrict.md), for the fact that a homomorphism of a finite product of fields onto a field vanishes on all factors but one and is an isomorphism on that one, applied to $\rho$ on $\mathfrak{S}$
- [Kernel membership in a finite product of fields is componentwise](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/mem-ker-iff.md), for the kernel of $\rho$ on $\mathfrak{S}$
- [A simple Hecke factor maps isomorphically onto the eigenform coefficient field](simple-hecke-factor-maps-onto-the-eigenform-coefficient-field.md)

## Expansion


The [simple-factor lemma](simple-hecke-factor-maps-onto-the-eigenform-coefficient-field.md) isolates the restriction isomorphism. Nilpotence of $\mathfrak{R}$ forces $\rho(\mathfrak{R})=0$, so the restriction to $\mathfrak{S}$ is surjective. The finite-product result then gives both the isomorphism on $\mathfrak{K}_1$ and vanishing on the other factors. The remaining step is to combine these vanishing statements with injectivity on $\mathfrak{K}_1$ to identify $\ker\rho=\mathfrak{U}$, then use the inverse map $\rho'$ to obtain $\xi_n-\rho'(a_n)\in\mathfrak{U}$ and $1-\rho'(1)\in\mathfrak{U}$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 526, proof of Theorem 1 (the map $\rho'$, the definition of $\mathfrak{U}$, and $\xi_n - \rho'(a_n) \in \mathfrak{U}$).
- H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, in Current Developments in Mathematics, 1995,
  International Press, 1994, pp. 1–154; read in the authors' version of 9 September 2007: §1.7, opening paragraph (the
  kernel of the homomorphism to the coefficient field).
