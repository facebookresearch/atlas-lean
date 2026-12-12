# Instance-relative typability

Let $\Gamma$ be a typing context and $n$ a natural number
such that every free type variable of $\Gamma$ is less than $n$, and let $e$ be an expression.
Then Algorithm W, run on $\Gamma$ and $e$ with fresh-variable counter $n$, succeeds if and only
if there are a type substitution $u$ and a monotype $\tau'$ such that $e$ has type $\tau'$ in
the context $u(\Gamma)$ obtained by applying $u$ to every type scheme of $\Gamma$.
