# Sparse Step

For a commutative-semiring start/end model on `Fin M` with transition weights $T$ and emission
weights $E$, an alphabet with decidable equality, predecessor sets $\mathrm{pred}(m)$, a count
parameter $q$, a letter $a$ and a vector $p$ of pairs $(p^f_n, p^t_n)$, the next vector has at
each state $m$ the pair $(f'_m, t'_m)$ with

$$f'_m = \Bigl(\sum_{n \in \mathrm{pred}(m)} p^f_n\, T_{n,m}\Bigr) E_m(a), \qquad
  t'_m = \Bigl(\sum_{n \in \mathrm{pred}(m)} p^t_n\, T_{n,m}\Bigr) E_m(a) + c_m,$$

where $c_m = [m = j]\, p^f_i\, T_{i,j}\, E_j(a)$ when $q$ counts the edge $i \to j$, and
$c_m = [m = i \wedge a = y]\, f'_m$ when $q$ counts readings of $y$ in $i$. Source: Miklós and
Meyer (2005), Eqs. (3), (6) and Theorem 2.
