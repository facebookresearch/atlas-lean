# Common superstrings with multiplicities

For an alphabet size $k$ (the symbols
$0, \dots, k - 1$), a list $R$ of strings and multiplicities $l : \mathbb{N} \to \mathbb{N}$, a
string $S$ is a solution when its symbols are below $k$, every string of $R$ is a substring of
$S$, and every symbol $c < k$ occurs exactly $l_c$ times in $S$, $L_c(S) = l_c$.

## Sources

- E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard", BMC Bioinformatics 14 (Suppl 5) (2013), S7, section "NP-hardness proof", the definition of the Common Superstring with Multiplicities problem.
