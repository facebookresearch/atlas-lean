# Strong normalization of F-omega terms

Take any kind signature and admissible term signature of $F_\omega$. Let $\Gamma$ be a context,
possibly empty, $M$ a term and $A$ a type. Suppose that $\Gamma\vdash M:A$ is derivable with
$\beta\eta$-conversion of types. Then $M$ is strongly normalizing for full $\beta\eta$-reduction:
there is no infinite sequence of terms $M_i$, indexed by $i=0,1,2,\ldots$, with

$$
M=M_0\to_{F_\omega} M_1\to_{F_\omega} M_2\to_{F_\omega}\cdots .
$$

Steps may occur under binders and inside type arguments
and annotations. There is no requirement that $M$ be closed.

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)
- [Contexts and kinding in F-omega](f-omega-kinding.md)
- [Beta-eta reduction and conversion of F-omega types](f-omega-type-conversion.md)
- [Typing F-omega terms with beta-eta conversion](f-omega-typing.md)
- [Full beta-eta reduction of F-omega terms](f-omega-full-reduction.md)

## Proof depends on

- [Kind-indexed candidate semantics for F-omega](../kind-indexed-candidate-semantics-for-f-omega.md)
- [Strong normalization of beta-eta reduction on F-omega types](f-omega-type-beta-eta-normalization.md)

## Related topics

- [Strong normalization of System F](../strong-normalization-of-system-f.md)
- [Strong normalization of F-omega type constructors](../strong-normalization-of-f-omega-type.md) treats $\beta$-reduction in the pure type system presentation.

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), Definition 15.1, pp. 54–55, and §16, Definition 16.1, Theorem 16.14, Lemma 16.15(ii) and the paragraph on kind assignments following its proof, pp. 57 and 62–63.
- J.-Y. Girard, Y. Lafont and P. Taylor, [*Proofs and Types*](https://paultaylor.eu/stable/prot.pdf), Cambridge University Press, 1989, web reprint 2003, Chapter 14, opening theorem, p. 113 (the System F case).
- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*, thèse d'État, Université Paris 7, 1972 (not read; unverified).
