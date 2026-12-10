# Superwalks with multiplicities

For an alphabet size $\sigma$ (the symbols
$0, \dots, \sigma - 1$), an order $k$, a list of reads and multiplicities $m : \mathbb{N} \to
\mathbb{N}$ indexed by edge number, a string $S$ is a solution when its symbols are below
$\sigma$, it has length at least $k$ (so it spells a walk), every read is a substring of $S$
(i.e. a contiguous subwalk), and every edge $j < \sigma^{k+1}$ is traversed exactly $m_j$ times.

## Sources

- E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard", BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 2 (the de Bruijn superwalk with multiplicities problem).
