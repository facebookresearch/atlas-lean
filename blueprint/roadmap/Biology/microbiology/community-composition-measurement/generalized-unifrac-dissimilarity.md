# Generalized UniFrac dissimilarity

Fix a finite rooted tree with nonnegative branch lengths $b_e$. Two probability distributions on its leaves give descendant masses $p_e$ and $q_e$ beneath each branch $e$. Keep just the branches $E_+=\{e:p_e+q_e>0\}$. For $0\le\alpha\le1$ set $w_e=b_e(p_e+q_e)^\alpha$, and assume $\sum_{e\in E_+}w_e>0$. The generalized UniFrac dissimilarity is

$$d^{(\alpha)}(p,q)=\frac{\sum_{e\in E_+}w_e\,|p_e-q_e|/(p_e+q_e)}{\sum_{e\in E_+}w_e}.$$

Each relative difference is between zero and one, so their weighted average is too. At $\alpha=1$ the numerator simplifies to $\sum_e b_e|p_e-q_e|$, giving normalized weighted UniFrac. At $\alpha=0$, the relative differences still use abundances. The *unweighted* presence/absence distance is obtained by replacing each branch mass by its indicator of being positive before evaluating the $\alpha=0$ formula. Merely setting $\alpha=0$ does not do that replacement.

## Sources

- J. Chen et al., “Associating microbiome composition with environmental covariates using generalized UniFrac distances,” *Bioinformatics* 28 (2012), 2106–2113, §2.1, definition of $d^{(\alpha)}$ and endpoint discussion. [Journal article](https://doi.org/10.1093/bioinformatics/bts342).
- C. Lozupone and R. Knight, “UniFrac: a New Phylogenetic Method for Comparing Microbial Communities,” *Applied and Environmental Microbiology* 71 (2005), 8228–8235, for the original unique-branch-length statistic rather than the parameterized family. [Journal article](https://doi.org/10.1128/AEM.71.12.8228-8235.2005).
