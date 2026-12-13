# k-consistency

A binary CSP $P$ is $k$-consistent within domains $\mathrm{dom}$ when,
for every set $S$ of $k - 1$ variables and every partial solution $\tau$ of $P$ within
$\mathrm{dom}$ that assigns exactly the variables of $S$, every variable $y \notin S$ has a value
$b \in \mathrm{dom}(y)$ such that $\tau$ together with $y = b$ is again a partial solution.
Every binary CSP is $0$-consistent, vacuously.
