# Admissibility of split maps detects weak idempotent completeness

For an exact category $\mathcal E$, the following are equivalent:

1. $\mathcal E$ is weakly idempotent complete.
2. Every split epimorphism of $\mathcal E$ is an admissible epimorphism.
3. Every split monomorphism of $\mathcal E$ is an admissible monomorphism.

## Proof sketch

For a split epimorphism $r:B\to C$, weak idempotent completeness
provides its kernel $K\to B$. The splitting identifies the pair with
$K\to K\oplus C\to C$. Split exact pairs are conflations, so $r$
is admissible. Dualize to treat split monomorphisms. The converses
use that admissible epimorphisms have kernels and admissible
monomorphisms have cokernels.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Admissible epimorphisms](../../../not-yet-classified/basic/is-admissible-epi.md)
- [Admissible monomorphisms](../../../not-yet-classified/basic/is-admissible-mono.md)
- [Weak idempotent completeness](weak-idempotent-completeness.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Remark 7.4 and Corollary 7.5 ([author version](https://arxiv.org/abs/0811.1480)).
