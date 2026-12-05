# Admissible cancellation detects weak idempotent completeness

For an exact category $\mathcal E$, weak idempotent completeness is
equivalent to the following cancellation law: for every composable
$A\xrightarrow{f}B\xrightarrow{g}C$, if $g f$ is an admissible
epimorphism then $g$ is an admissible epimorphism. It is also equivalent
to the dual law: if $g f$ is an admissible monomorphism then $f$ is an
admissible monomorphism.

## Proof sketch

Pull back the admissible epimorphism $gf:A\to C$ along $g:B\to C$.
The projection $B\times_C A\to A$ is split by $(f,1_A)$, so it has
a kernel by weak idempotent completeness. The composite of this
kernel with the projection to $B$ is a kernel of $g$, by the
pullback universal property. The obscure axiom applies to $g$ and
$gf$. Conversely apply the asserted cancellation to $g$ and a right
inverse of $g$. Every split epimorphism is then admissible, which
implies weak idempotent completeness. The dual argument gives the
monomorphism version.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Admissible epimorphisms](../../../not-yet-classified/basic/is-admissible-epi.md)
- [Admissible monomorphisms](../../../not-yet-classified/basic/is-admissible-mono.md)
- [Weak idempotent completeness](weak-idempotent-completeness.md)

## Proof depends on

- [The obscure axiom for admissible morphisms](obscure-axiom-for-admissible-morphisms.md)
- [Admissibility of split maps detects weak idempotent completeness](split-maps-are-admissible.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Proposition 7.6 and its dual ([author version](https://arxiv.org/abs/0811.1480)).
