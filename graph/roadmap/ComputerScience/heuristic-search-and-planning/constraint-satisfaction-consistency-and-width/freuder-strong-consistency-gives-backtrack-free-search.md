# Freuder: strong (w+1)-consistency gives backtrack-free search

Let a [binary constraint network](../ac-3-algorithm/binary-csp.md) have finitely many variables and finite domains (possibly empty), and let $d$ be an ordering of its variables whose width in the [constraint graph](constraint-graph-orderings-and-width.md) is $w$. If the network is [strongly $k$-consistent](strong-k-consistency.md) within its domains for some $k > w$, then $d$ is [backtrack-free](backtrack-free.md): for every variable $y$, every partial solution that assigns exactly the variables placed before $y$ in $d$ extends to a partial solution that also assigns $y$ a value of its domain. So a search that assigns the variables in the order $d$, giving each variable a value consistent with all constraints to the earlier variables, never reaches a variable without such a value.

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44, Theorem 1 and the argument after it (p. 36), attributed there to E. C. Freuder, *A sufficient condition for backtrack-free search*, J. ACM 29 (1982) 24–32. Kumar states the existence of a backtrack-free order when $k$ exceeds the width of the graph; the argument shows that every ordering of width $w < k$ is one. <http://cse.unl.edu/~choueiry/Documents/kumar-survey.pdf>
