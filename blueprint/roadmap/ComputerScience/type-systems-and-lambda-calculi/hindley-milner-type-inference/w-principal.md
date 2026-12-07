# Instance-relative principality

Let $\Gamma$ be a typing context and $n$ a natural
number such that every free type variable of $\Gamma$ is less than $n$, and suppose Algorithm W,
run on $\Gamma$ and an expression $e$ with fresh-variable counter $n$, succeeds and returns a
substitution $s$, a monotype $\tau$ and a counter $n'$. Then $e$ has type $\tau$ in the context
$s(\Gamma)$, and for every type substitution $u$ and monotype $\tau'$ such that $e$ has type
$\tau'$ in the context $u(\Gamma)$ there is a type substitution $r$ with $u(x) = r(s(x))$ for
every free type variable $x$ of $\Gamma$ and $\tau' = r(\tau)$.
