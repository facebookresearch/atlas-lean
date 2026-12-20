# Strong normalization of beta-eta reduction on F-omega types

Fix a kind signature of $F_\omega$. Let $\Gamma$ be a context, possibly empty, $A$ a type
and $K$ a kind. If $\Gamma\vdash A:K$, then $A$ is strongly normalizing for type-level
$\beta\eta$-reduction. That is, there is no infinite sequence of types $A_0,A_1,\ldots$,
taken up to renaming bound variables, with

$$
A=A_0\to_{\mathrm{ty}} A_1\to_{\mathrm{ty}} A_2\to_{\mathrm{ty}}\cdots .
$$

## Depends on

- [Syntax and signatures of F-omega](f-omega-syntax.md)
- [Contexts and kinding in F-omega](f-omega-kinding.md)
- [Beta-eta reduction and conversion of F-omega types](f-omega-type-conversion.md)

## Sources

- J. H. Gallier, "On Girard's 'candidats de réductibilité'", in P. Odifreddi (ed.), *Logic and Computer Science*, Academic Press, 1990, [author's copy of 13 November 2012](https://www.cis.upenn.edu/~jean/sngirard.pdf), §14, p. 51, Definition 14.5 and the paragraph immediately before Definition 14.6.
