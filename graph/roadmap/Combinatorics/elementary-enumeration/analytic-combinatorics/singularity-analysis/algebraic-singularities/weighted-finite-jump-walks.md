# Weighted walks with a finite jump set

Take a finite set $J\subset\mathbb Z$ with minimum $-c<0$ and maximum $d>0$, and give each $j\in J$ a real weight $s_j>0$. A length-$n$ walk starts at height $0$ and has increments in $J$, with weight the product of its increment weights (the empty walk has weight $1$). A bridge ends at $0$. A meander has all heights nonnegative, and an excursion is a meander ending at $0$. The step polynomial is $S(u)=\sum_{j\in J}s_j u^j$, a Laurent polynomial. Write $B_n$ and $E_n$ for total bridge and excursion weights and $B(z)=\sum_{n\ge0}B_nz^n$, $E(z)=\sum_{n\ge0}E_nz^n$ for their ordinary series. In the meander series $F(z,u)$, $z$ records length and $u$ records terminal height, so $F(z,0)=E(z)$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.8.1, walk types, step Laurent polynomial and positive-weight convention in footnote 14, printed pp. 506–507. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
