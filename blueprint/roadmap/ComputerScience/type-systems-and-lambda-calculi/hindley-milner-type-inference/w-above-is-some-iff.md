# Instance-relative typability for every context

Let $\Gamma$ be a typing context, $e$
an expression, and $m$ one more than the largest free type variable of $\Gamma$ ($1$ when
$\Gamma$ has none). Then Algorithm W, run on $\Gamma$ and $e$ with fresh-variable counter $m$,
succeeds if and only if there are a type substitution $u$ and a monotype $\tau'$ such that $e$
has type $\tau'$ in the context $u(\Gamma)$.
