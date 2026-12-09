# Genus of a function field

Let $F$ be a function field over a field $K$, that is, a finite extension of $K(t)$. The genus of
$F/K$ is the $K$-finrank of the quotient
$$
\mathcal{A}_F / (\mathcal{A}_F(0) + F),
$$
where $\mathcal{A}_F$ is the adele ring, $\mathcal{A}_F(0)$ is the subspace of integral adeles,
and $F$ denotes its image under the principal (diagonal) embedding $f \mapsto (f)_v$. This
natural-valued finrank is $0$ if the quotient is infinite-dimensional over $K$.

## Remarks

The source's claims beyond the statement above. For the classical genus formula when $K$ is the
full constant field, see Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Corollary
1.5.5. See also [the genus when the divisor maximum is attained](../../algebraic-curves/divisors-on-curves/genus-ff-eq-of-genus-reached.md)
and [the index-of-specialty formula for adelic quotients](../../algebraic-curves/divisors-on-curves/index-of-specialty-eq-of-genus-reached.md)
for the corresponding statements under their respective hypotheses.

## Sources

- Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Corollary 1.5.5. Problem `faltings` of the lean-eval benchmark (https://github.com/leanprover/lean-eval/blob/38361be884302c7edce1908c4aef8296eb2cb27e/manifests/problems/faltings.toml).
