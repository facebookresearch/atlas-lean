# Backtrack-free ordering

Let $P$ be a binary CSP with finitely many variables and let
$d$ be an ordering of its variables, a bijection onto the positions $\{0, \ldots, |X| - 1\}$.
The ordering $d$ is backtrack-free within domains $\mathrm{dom}$ when, for every variable $y$,
every partial solution of $P$ within $\mathrm{dom}$ that assigns exactly the variables placed
before $y$ extends to a partial solution that also assigns $y$ a value of $\mathrm{dom}(y)$.
