# Diagonal enumeration of the quadrant grid

The diagonal enumeration $\mathrm{pair} : \mathbb{N} \to \mathbb{N} \times \mathbb{N}$ used to encode the grid is given by the recursion

$$
\begin{aligned}
\mathrm{pair}(0) &= (0,0),\\
\mathrm{pair}(n+1) &= (j+1,0) &&\text{if } \mathrm{pair}(n)=(0,j),\\
\mathrm{pair}(n+1) &= (i,j+1) &&\text{if } \mathrm{pair}(n)=(i+1,j).
\end{aligned}
$$

## Sources

- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, “Products of ‘transitive’ modal logics”, *Journal of Symbolic Logic* 70(3):993–1021, 2005, doi:10.2178/jsl/1122038925. Read in the [authors' copy](https://kuag19.github.io/homepage/prod.pdf): §5.1, pp. 14–15 (recursion, inverse, wall and left-neighbor indices; Fig. 2), and §5.3, pp. 21–22 (the regions $\mathrm{plane}_n$).
- A. Kurucz, “Combining modal logics”, *Handbook of Modal Logic*, Elsevier, 2007, pp. 869–924. Read in the [author's copy](https://kuag19.github.io/homepage/combi.pdf): §3.4, p. 38 (Fig. 6 and the enumeration) and p. 40 (initial regions).
