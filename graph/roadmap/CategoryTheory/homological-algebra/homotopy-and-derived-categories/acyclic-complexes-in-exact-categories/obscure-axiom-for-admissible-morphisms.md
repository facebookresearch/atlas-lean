# The obscure axiom for admissible morphisms

Let $\mathcal E$ be an exact category. If $i:A\to B$ has a cokernel and
$j i:A\to C$ is an admissible monomorphism, then $i$ is an admissible
monomorphism. Dually, if $p:B\to C$ has a kernel and $p q:A\to C$ is an
admissible epimorphism, then $p$ is an admissible epimorphism.

## Proof sketch

Write $c:B\to D$ for a cokernel of $i$. Form the admissible pushout
of $ji$ along $i$. The biproduct presentation of that pushout shows
that the column $(i,ji):A\to B\oplus C$ is an admissible monomorphism
(up to the sign on the pushout presentation). Apply the automorphism
$(b,z)\mapsto(b,z-jb)$ of $B\oplus C$ to obtain $(i,0)$.
Its cokernel is $c\oplus 1_C:B\oplus C\to D\oplus C$ and therefore is
admissible. Pull it back along $D\to D\oplus C$ to see that $c$ is
admissible, with $i$ as its kernel. The other assertion follows in
the opposite exact category.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Admissible monomorphisms](../../../not-yet-classified/basic/is-admissible-mono.md)
- [Admissible epimorphisms](../../../not-yet-classified/basic/is-admissible-epi.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Proposition 2.16 and Remark 2.17 ([author version](https://arxiv.org/abs/0811.1480)).
