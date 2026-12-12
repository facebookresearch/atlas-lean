# Potential of two-locus selection with uniform mutation

For an $A \times A$ matrix $W$,
with $n$ the number of elements of $A$, a real number $\tau$ and a pair $z = (x, y)$ of vectors,
`potential W τ z` is
$P(x, y) = (x^\top W y)^{1 - n\tau} \prod_i x_i^{\tau} \prod_j y_j^{\tau}$, with real powers:
for a positive base $a$, $a^b = \exp(b \log a)$; $a^0 = 1$ for every $a$, and $0^b = 0$ for
$b \ne 0$. Every base is nonnegative wherever the potential is used: on pairs of
allele-frequency vectors with positive mean fitness.

## Sources

- introduced here, for the potential function of Theorem 20 of R. Mehta, I. Panageas, G. Piliouras, P. Tetali and V. V. Vazirani, *Mutation, sexual reproduction and survival in dynamic environments*, 8th Innovations in Theoretical Computer Science Conference (ITCS 2017), LIPIcs 67 (2017), 16:1–16:29 (the version read; Theorem 7.2 of arXiv:1511.01409v3), which is stated there on pairs of allele-frequency vectors for $\tau \le 1/n$.
