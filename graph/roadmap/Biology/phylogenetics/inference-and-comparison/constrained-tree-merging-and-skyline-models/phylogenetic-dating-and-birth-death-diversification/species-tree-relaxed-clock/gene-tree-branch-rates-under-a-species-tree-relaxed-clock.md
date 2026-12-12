# Gene-tree branch rates under a species-tree relaxed clock

Fix a gene-tree branch embedded in a dated species tree, with a finite nonempty set of species-tree branches $j$. Let $c > 0$ be the clock rate of the locus, $R_j > 0$ the relative rate of species-tree branch $j$, $L_j \ge 0$ the time the gene-tree branch spends inside branch $j$, and $l = \sum_j L_j > 0$ its total duration. Under the species-tree relaxed clock the expected number of substitutions per site accumulated inside branch $j$ is $S_j = (c R_j) L_j$. Then the total expected number of substitutions per site along the gene-tree branch is

$$E = \sum_j S_j = c \sum_j R_j L_j,$$

and the rate assigned to the gene-tree branch, the total expected number of substitutions divided by the total duration, is

$$r = \frac{E}{l} = c\,\frac{\sum_j R_j L_j}{\sum_j L_j}.$$

It satisfies $c \min_j R_j \le r \le c \max_j R_j$, and $r = c R_k$ whenever $L_j = 0$ for every $j \ne k$.

## Remarks

The source's claims beyond the statement above. For its two-species example the source computes: "The gene tree branch rates for the illustrated example (fig. 1 and table 1) are therefore: $r_a = \frac{\Sigma E(S_a)}{l_a} = \frac{0.00135}{1.5} = 0.0009$ (7) $r_b = \frac{\Sigma E(S_b)}{l_b} = \frac{0.00165}{1.5} = 0.0011$ (8)" (New Approaches, "Species Tree Relaxed Clocks").

## Sources

- H. A. Ogilvie, R. R. Bouckaert, A. J. Drummond, "StarBEAST2 brings faster species tree inference and accurate estimates of substitution rates", *Molecular Biology and Evolution* 34(8) (2017) 2101–2114, New Approaches, "Species Tree Relaxed Clocks" (Equations (7)–(8), Figure 1 and Table 1), and Results, "Species Tree Relaxed Clocks Prevent SPILS", <https://doi.org/10.1093/molbev/msx126> (PMC5850801).
