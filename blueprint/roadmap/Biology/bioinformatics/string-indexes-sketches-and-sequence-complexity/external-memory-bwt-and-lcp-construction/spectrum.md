# The k-mer spectrum of a string

For a natural number $k$ and a string
$s = s_0 s_1 \cdots s_{n-1}$, a list over a type $\alpha$ with decidable equality, the $k$-mer
spectrum of $s$ is the integer vector indexed by the words $w$ of length $k$ over $\alpha$ (maps
$\{0, \dots, k - 1\} \to \alpha$) whose entry at $w$ is the number of occurrences of $w$ in $s$:
the number of offsets $i$ with $i + k \le n$ at which the window $s_i s_{i+1} \cdots s_{i+k-1}$ of
$s$ is $w$.

## Sources

- M. Ghodsi, B. Liu and M. Pop, BMC Bioinformatics 12 (2011), 271, Results, section "Algorithm", subsection "Word-based Filter".
