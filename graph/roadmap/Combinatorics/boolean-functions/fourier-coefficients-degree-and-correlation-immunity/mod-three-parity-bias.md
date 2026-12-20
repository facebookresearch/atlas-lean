# Parity-bias energy of the three residue gates

For each residue modulo three, consider the indicator that the sum of $n$ input signs has
that residue, centered by subtracting $1/3$. Fix a parity on the coordinate set $S$. The
sum over the three residues of their squared uniform correlations with this parity is
$(2/3)(3/4)^{|S|}(1/4)^{\max\{n-|S|,0\}}$. The three correlations sum to zero. In
particular, the squared correlation of any one centered residue gate is at most
$(4/9)(3/4)^n$. For nonempty $S$ the centering has no effect on the correlation.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Definition 6.2, p. 144, specifies regularity. Exercise 6.21, p. 166, asks for the Fourier expansion and regularity of the indicator of divisibility by three. The energy identity across all three centered residue indicators and its individual bounds are proved here.
