# Genus of a function field

Let $F$ be a function field over a field $K$, that is, a finite extension of $K(t)$. The genus of
$F/K$ is the $K$-finrank of the quotient $\mathcal{A}_F / (\mathcal{A}_F(0) + F)$,
where $\mathcal{A}_F$ is the adele ring, $\mathcal{A}_F(0)$ is the subspace of integral adeles,
and $F$ denotes its image under the principal (diagonal) embedding $f \mapsto (f)_v$. This
natural-valued finrank is $0$ if the quotient is infinite-dimensional over $K$.

## Remarks

For related results that cite Sutherland’s Lecture 22, see
[the genus when the divisor maximum is attained](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/genus-ff-eq-of-genus-reached.md)
and [the index-of-specialty formula for adelic quotients](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/index-of-specialty-eq-of-genus-reached.md).

## Sources

- J. Xu, [*LeanEval: Faltings' theorem* (lines 97–120)](https://github.com/leanprover/lean-eval/blob/38361be884302c7edce1908c4aef8296eb2cb27e/LeanEval/AlgebraicGeometry/Faltings.lean#L97-L120).
