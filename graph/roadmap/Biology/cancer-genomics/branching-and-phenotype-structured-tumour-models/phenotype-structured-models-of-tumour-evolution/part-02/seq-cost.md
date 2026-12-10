# Cost of a sequence of events

The cost of a sequence of events $E = (e_1, \dots, e_k)$
applied to a copy-number profile $u$ under the cost function $f$ is the sum of the costs of the
successive events,
$\mathrm{cost}_f(u, E) = \sum_{j=1}^{k} \mathrm{cost}_f(u\langle e_1, \dots, e_{j-1}\rangle,
e_j)$; the empty sequence costs $0$.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Minimum cost transformations", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
