# A fixed marked offset gives an iterated Hofstadter count

Let $k \ge 1$ and let $x_k$ be
the fixed point starting with $k$ of the substitution $k \mapsto k\,1$, $a \mapsto a+1$ for
$a \ne k$. Suppose each block obtained by applying $j$ iterations of the substitution to a
letter of $x_k$ has exactly one letter satisfying the decidable predicate $P$, always at the
same zero-based offset $d$. Then for every natural $n$, the number of letters satisfying $P$ in
the first $n+d$ letters of $x_k$ is $F_k^j(n)$.
