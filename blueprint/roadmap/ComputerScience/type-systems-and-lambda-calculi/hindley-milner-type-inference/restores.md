# Restoring a context after a substitution

Let $\Gamma$ be a typing context and $s$, $r$
type substitutions. Then $r$ restores $\Gamma$ after $s$ when $r(s(\alpha)) = \alpha$ for every
free type variable $\alpha$ of $\Gamma$. Nothing is required of $r$ on other type variables.
