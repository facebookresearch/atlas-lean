# Score of an alignment column

For proteins $a$ and $b$ (lists of atom positions) and a
displacement $g$ of $b$, a column pairing atom $i$ of $a$ with atom $j$ of $b$ scores
$20 / (1 + (d / 2.24)^2)$ with $d$ the distance from $a_i$ to $g(b_j)$; gap columns, and indices
outside the proteins, score $0$.

## Sources

- L. Martínez, R. Andreani and J. M. Martínez, "Convergent algorithms for protein structural alignment", BMC Bioinformatics 8 (2007), article 306, doi:10.1186/1471-2105-8-306, section "Results and Discussion", subsection "The STRUCTAL algorithm", Equation (1).
