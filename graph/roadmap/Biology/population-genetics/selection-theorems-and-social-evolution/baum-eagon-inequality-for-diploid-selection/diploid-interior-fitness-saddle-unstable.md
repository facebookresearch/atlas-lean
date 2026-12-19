# An interior saddle of diploid mean fitness is unstable

**Theorem (Felsenstein, Section II.9, pp. 103 and 105).** Let $W$ be a symmetric $n\times n$ matrix of positive genotype viabilities. On the allele-frequency simplex $\Delta=\{p\in\mathbb R^n:p_i\ge 0,\ \sum_i p_i=1\}$, write $\bar w(p)=p^\top Wp$ for mean fitness and $F_i(p)=p_i(Wp)_i/\bar w(p)$ for the diploid selection update. Suppose $F(p^*)=p^*$ and every coordinate of $p^*$ is positive. If $p^*$ is a saddle of $\bar w$ on $\Delta$, meaning that there are points in $\Delta$ with strictly higher and strictly lower mean fitness arbitrarily close to $p^*$, then $p^*$ is unstable under iteration of $F$ on $\Delta$.

## Depends on

- [Diploid selection strictly increases mean fitness off equilibria](diploid-mean-fitness-lt-diploid-mean-fit.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section II.9, p. 101, equations (II-121)–(II-122) for the update, and pp. 103 and 105, “Stability and Mean Fitness” and the discussion of the interior saddle in Figure 2.9.
