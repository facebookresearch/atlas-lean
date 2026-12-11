# A forced edge is one whose overlap has a unique left and a unique right extension

Let $K$ be a finite set of DNA words over $\{A, C, G, T\}$, all of length $k \ge 1$, with an
edge $u \to v$ between $u, v \in K$ when the last $k - 1$ letters of $u$ are the first $k - 1$
letters of $v$; the edge is forced when $u$ has out-degree $1$ and $v$ has in-degree $1$. For
every word $p$ (of any length) and letters $a$ and $b$, write $a p$ for $p$ preceded by $a$ and
$p b$ for $p$ followed by $b$. Then $a p \to p b$ is a forced edge if and only if $a$ is the
only letter $x$ with $x p \in K$ and $b$ is the only letter $y$ with $p y \in K$.

## Sources

- R. Chikhi, A. Limasset and P. Medvedev (2016), §3 (compactable strings: $u \to v$, with $u$ the only in-neighbour of $v$ and $v$ the only out-neighbour of $u$). The criterion by letters is derived here.
