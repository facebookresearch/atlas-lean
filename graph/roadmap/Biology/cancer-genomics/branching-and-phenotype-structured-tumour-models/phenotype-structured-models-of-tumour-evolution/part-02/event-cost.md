# Cost of an event

The cost of applying the event $e = (s, t, \delta)$ to a copy-number
profile $u$ under the cost function $f$ is the maximum cost over the affected positions,
$\mathrm{cost}_f(u, e) = \max_{s \le i \le t} f(u_i, \delta)$. The maximum ranges over the
nonempty interval $[s, t]$, null positions included.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
