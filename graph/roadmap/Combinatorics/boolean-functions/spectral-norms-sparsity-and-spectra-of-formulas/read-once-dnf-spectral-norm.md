# Spectral norm of a read-once disjunction of equal-width terms

Split the bits into $s$ disjoint blocks of $w$ bits. In each block fix any one satisfying
pattern. Return $-1$ if at least one block matches its pattern and $+1$ otherwise. For
$q=1-2^{-w}$ the sum of the absolute values of all uniform Fourier coefficients is
$|2q^s-1|+2(2q)^s-2q^s$. The formula allows no terms or zero-width terms; in particular
for $w=2$ the growing term is $2(3/2)^s$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 4.14, p. 97, gives the Fourier coefficients of tribes. Exercise 4.8, p. 108, asks for the exact spectral one-norm of a read-once equal-width DNF. The displayed closed form for arbitrary satisfying block patterns is proved here.
