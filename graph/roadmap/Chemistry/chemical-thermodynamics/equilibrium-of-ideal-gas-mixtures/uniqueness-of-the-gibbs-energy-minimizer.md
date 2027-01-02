# Uniqueness of the Gibbs-energy minimizer of an ideal-gas mixture

Take $N$ species, $T$, $p$, $p^\circ$, $R$, $\mu^\circ$ and the [Gibbs energy](gibbs-energy-of-an-ideal-gas-mixture.md) $G$ of the ideal-gas mixture as there, and $K \ge 1$ elements, the $K \times N$ matrix $A$ with entries $A_{ki} \ge 0$ in which every species contains at least one atom, a vector $b \in \mathbb{R}^K$ and the element-balance polytope $P_b = \{ n \in \mathbb{R}^N : n_i \ge 0 \text{ for every } i,\ An = b \}$ as on the page on [strictly positive minimizers](gibbs-energy-minimizers-are-strictly-positive.md). Suppose that the $K$ rows of $A$ are linearly independent, that $K < N$, and that $P_b$ contains a point $m$ with $m_i > 0$ for every $i$. Then $G$ has at most one minimizer on $P_b$: if $n, n' \in P_b$ both satisfy $G(n) \le G(n'')$ and $G(n') \le G(n'')$ for every $n'' \in P_b$, then $n = n'$.

## Remarks

The source's claims beyond the statement above. Powers and Paolucci parametrize $P_b$ by $n = n^* + D\zeta$, where the $N - K$ columns of $D$ form a basis of the null space of $A$ (§II.A, eqs. (2) and (3), p. 849), compute the Hessian of the Gibbs energy in $\zeta$ at fixed temperature and pressure (§III.B, eqs. (61) and (62), p. 852), and show that it is positive definite at every strictly positive composition (eqs. (63) and (64), p. 852). With the boundary excluded (p. 853), they conclude that the minimum is attained in the interior and is unique. They note that the case $N \le K$ needs only a small change of the argument (§II, p. 848).

## Depends on

- [Gibbs energy of an ideal-gas mixture](gibbs-energy-of-an-ideal-gas-mixture.md)

## Proof depends on

- [Minimizers of the Gibbs energy of an ideal-gas mixture are strictly positive](gibbs-energy-minimizers-are-strictly-positive.md)

## Sources

- J. M. Powers and S. Paolucci, "Uniqueness of chemical equilibria in ideal mixtures of ideal gases", *American Journal of Physics* 76 (2008), no. 9, pp. 848–855, §II, p. 848, and §II.A, eqs. (1)–(3), p. 849 (the full-rank element matrix with fewer elements than species), §III.A, pp. 851–852 (a positive definite Hessian makes an interior critical point the unique global minimum), and §III.B, eqs. (57)–(64), pp. 852–853 (the isothermal-isobaric case). [Author's copy](https://academicweb.nd.edu/~powers/paper.list/ajp.pdf)
