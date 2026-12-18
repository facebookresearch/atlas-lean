# Nontriviality of Shimura's quotient

Let $J$, $\mathfrak{T}$, $f$, $K$, $\mathfrak{U}$, the abelian subvariety $C$ and the triple $(A, \nu, \theta)$ be as in
[Shimura's abelian subvariety $C$ and the quotient](abelian-subvariety-c-and-the-quotient.md). Then $J \neq C$. Hence
$\dim A > 0$, and $\theta \colon K \to \mathrm{End}(A) \otimes \mathbb{Q}$ is injective.

## Proof sketch

Shimura's proof: if $J = C$, then $\{x \in D_J \mid \delta\alpha(x) = 0 \text{ for all } \alpha \in \mathfrak{U}\} = \{0\}$, and the
[$\mathfrak{T}_{\mathbb{C}}$-isomorphism between $D_J$ and $\mathfrak{T}_{\mathbb{C}}$](cusp-forms-free-of-rank-one-over-the-hecke-algebra.md)
turns this into

$$\{\xi \in \mathfrak{T}_{\mathbb{C}} \mid \mathfrak{U}\xi = 0\} = \{0\}.$$

Taking the largest non-negative integer $q$ with $\mathfrak{K}_1 \mathfrak{R}^q \neq \{0\}$, where $\mathfrak{R}^0 = \mathfrak{T}$, the left
side contains $\mathfrak{K}_1 \mathfrak{R}^q$, a contradiction.

## Depends on

- [Shimura's abelian subvariety $C$ and the quotient $(A, \nu, \theta)$](abelian-subvariety-c-and-the-quotient.md)

## Proof depends on


- [Shimura's abelian subvariety $C$ and the quotient $(A, \nu, \theta)$](abelian-subvariety-c-and-the-quotient.md)
- [Weight-two cusp forms are free of rank one over the Hecke algebra](cusp-forms-free-of-rank-one-over-the-hecke-algebra.md)
- [Decomposition of the Hecke algebra of the modular Jacobian](decomposition-of-the-hecke-algebra.md), for $\mathfrak{T} = \mathfrak{R} \oplus \mathfrak{K}_1 \oplus \dots \oplus \mathfrak{K}_r$
- [The ideal $\mathfrak{U}$ of the Hecke algebra attached to an eigenform](ideal-of-the-hecke-algebra-attached-to-an-eigenform.md), for $\mathfrak{U}$
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](holomorphic-one-forms-and-tangent-space.md), for the injectivity of $\delta$ of a surjective homomorphism
- [Quotient of an abelian variety by an abelian subvariety](../../abelian-varieties/quotient-by-an-abelian-subvariety.md), for $\dim A = \dim J - \dim C$
- [When Shimura’s subvariety is the whole Jacobian, the common kernel on forms vanishes](common-kernel-of-hecke-pullbacks.md)
- [The Hecke module identification transports vanishing to the algebra](transport-to-hecke-annihilator.md)
- [The Hecke ideal kills the last nonzero radical layer of the first component](last-radical-layer-in-annihilator.md)
- [The coefficient field acts faithfully on a positive-dimensional quotient](field-action-on-nonzero-quotient.md)

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, pp. 526–527, proof of Theorem 1 (from "To prove $J \neq C$" to "Thus $J \neq C$, so that
  $\dim(A) > 0$, and $\theta$ is injective", with the displayed condition $(*)$ and the integer $q$).
