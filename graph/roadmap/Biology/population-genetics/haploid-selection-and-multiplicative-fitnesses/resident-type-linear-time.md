# Computing the resident type of interacting trajectories at declared cost at most $3 n + 2$

The following hold:

* on every list of $n$ births, the residency computation has declared cost at most $3 n + 2$ under
  its cost model (one unit per birth, per forward move and per removed residency);
* on every ordered list of births, the lookup of its residency array at every $s \ge 0$ is the
  resident type $\varrho(s)$;
* for every $n \ge 1$, some ordered non-degenerate input of size $n$ has the property that every
  residency list whose lookup at every $s \ge 0$ is $\varrho(s)$ has at least $n$ entries.

The last clause is an output-size lower bound. The cost model is chosen here; the bound $3 n + 2$,
and the correctness on every ordered input, not only on non-degenerate ones, are derived here.

Source's version: Theorem 3.3 states that the algorithmic complexity of finding
$t \mapsto \varrho(t)$, $t \ge 0$, for any finite, nondegenerate, ordered input of size $n$ is
$\Theta(n)$. Its proof gives Algorithm 1, of runtime $O(n)$, and derives the lower bound from the
size of the output, $\Omega(n)$ in the worst case.

## Sources

- Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Theorem 3.3 and its proof (Section 4.2, Algorithm 1); numbering of arXiv:2502.11561v4 (the version read).
