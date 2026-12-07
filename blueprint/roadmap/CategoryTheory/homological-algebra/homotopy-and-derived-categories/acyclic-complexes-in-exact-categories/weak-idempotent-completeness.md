# Weak idempotent completeness

An additive category $\mathcal A$ is **weakly idempotent complete** if
every split epimorphism has a kernel. Equivalently, every split
monomorphism has a cokernel. Here *split* means that the morphism has a
one-sided inverse. For an exact category, apply this definition to the
underlying additive category; it does not depend on the exact structure.

## Proof sketch

If $r:B\to C$ has a section $s$ and a kernel $k:K\to B$, then
$1_B-sr$ factors uniquely as $k t$. The equations $t k=1_K$ and $t s=0$
make $(k,s):K\oplus C\to B$ an isomorphism with inverse $(t,r)$.
In particular $t$ is a cokernel of $s$. Apply this to the retraction
paired with any split monomorphism to get one implication. The other
is dual.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Lemma 7.1 and Definition 7.2 ([author version](https://arxiv.org/abs/0811.1480)).
