# Rank-weighted gap complexity

For $K\ge1$, enumerate the arms as $a_1,\ldots,a_K$ and
let $d_j=\mu_{a_1}-\mu_{a_j}$. This is the maximum of $j/d_j^2$ over $1\le j\le K$, with a
zero denominator contributing zero. The first entry therefore contributes zero, irrespective of
the enumeration. The enumeration is a parameter of the analysis, not a tie rule or a policy input.

## Sources

- J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*, COLT 2010, [author's copy](http://sbubeck.com/COLT10_ABM.pdf), §2, ranked gaps and the definition of $H_2$. For decreasing means and a unique best arm the source uses $\Delta_{(1)}=\Delta_{(2)}$, the smallest positive gap. Here the ordinary best arm gap is zero; for $K\ge2$ the two conventions give the same maximum.
