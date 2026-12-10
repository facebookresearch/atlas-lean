# Type schemes of an expression in a context

Let $\Gamma$ be a typing context, $e$ an
expression and $\sigma$ a type scheme. Then $e$ has the scheme $\sigma$ in $\Gamma$ when there
is a monotype $\tau$ with $\Gamma \vdash e : \tau$ such that the generalization of $\tau$ with
respect to $\Gamma$ is more general than $\sigma$. The context $\Gamma$ is not instantiated: its
free type variables stay fixed.
