# Applying an event

Applying the event $e = (s, t, \delta)$ to a copy-number profile $u$
gives the profile $u\langle e\rangle$ with $u\langle e\rangle_i = \max(u_i + \delta, 0)$ when
$s \le i \le t$ and $u_i > 0$, and $u\langle e\rangle_i = u_i$ otherwise. A copy number never
drops below $0$, and a null position stays null: amplification never raises a copy number $0$.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21 (Suppl 2) (2020), 198, section "Preliminary notions", https://doi.org/10.1186/s12864-020-6611-3 (open access: PMC7160889).
