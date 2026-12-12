# Typability under an unchanged context

Let $\Gamma$ be a typing context and $n$ a
natural number such that every free type variable of $\Gamma$ is less than $n$, and let $e$ be
an expression. Then $e$ has a monotype in $\Gamma$ itself if and only if Algorithm W, run on
$\Gamma$ and $e$ with fresh-variable counter $n$, succeeds with a substitution $s$, a monotype
$\tau$ and a counter $n'$, and some substitution $r$ restores $\Gamma$ after $s$, that is,
$r(s(\alpha)) = \alpha$ for every free type variable $\alpha$ of $\Gamma$.
