# Bucket elimination computes the marginal of the first variable

Let $F$ be a list of
well-scoped factors and let the variable $v$ be ranked first by an ordering of the variables. For
every assignment $x$, the product of the values at $x$ of the factors pending just before $v$ is
eliminated equals the marginal of $F$ at the value $x(v)$: the sum, over the assignments $y$ with
$y(v) = x(v)$, of the product of the values $f(y)$ of the factors of $F$. Source: Dechter (1999),
Theorem 3 (p. 58), for an ordering that starts with the queried variable.
