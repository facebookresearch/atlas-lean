# Simple acceptance of a moisture reading

For real tolerance limits
$0 \le T_L \le T_U \le 100$, the requested predicate accepts a reported value $y$
if and only if $T_L \le y \land y \le T_U$. Both limits are included; $y$ and the
limits are expressed as wet-basis moisture percentages.

## Sources

- JCGM 106:2012, §3.3.5 Note 1 and §8.2.1, specialized here to a two-sided wet-basis moisture specification.
