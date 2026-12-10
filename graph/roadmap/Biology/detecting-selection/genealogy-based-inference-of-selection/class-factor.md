# Factor of an allelic class on an epoch

For lineage data $D$, a class $c$, an epoch $i$
and a derived-allele frequency $x$, the factor $P(C^c_{i+1} \mid C^c_i, z^c_i)$ for the $C^c_i$
lineages of the class at $t_i$ to leave $C^c_{i+1}$ ancestors at $t_{i+1}$: `lineageProb` at the
coalescent time $(t_{i+1} - t_i) / (2 z^c_i)$ with $z^c_i$ = `classSize (N i) x c`.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eqs. (3) and (4).
