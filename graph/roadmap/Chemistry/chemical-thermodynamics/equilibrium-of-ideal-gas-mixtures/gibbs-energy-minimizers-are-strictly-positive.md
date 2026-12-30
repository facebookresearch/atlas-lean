# Minimizers of the Gibbs energy of an ideal-gas mixture are strictly positive

Take $N$ species, $T$, $p$, $p^\circ$, $R$, $\mu^\circ$ and the [Gibbs energy](gibbs-energy-of-an-ideal-gas-mixture.md) $G$ of the ideal-gas mixture as there. Let $K \ge 1$ be a number of chemical elements and $A = (A_{ki})$ a $K \times N$ matrix with entries $A_{ki} \ge 0$, the number of atoms of element $k$ in species $i$, such that every species contains at least one atom: for each $i$ some $A_{ki} > 0$. For a vector $b \in \mathbb{R}^K$ of element totals, let

$$P_b = \{\, n \in \mathbb{R}^N : n_i \ge 0 \text{ for every } i,\ An = b \,\}$$

be the element-balance polytope. Suppose that the $K$ rows of $A$ are linearly independent, that $K < N$, and that $P_b$ contains a point $m$ with $m_i > 0$ for every $i$. Then every minimizer of $G$ on $P_b$ is strictly positive: if $n \in P_b$ and $G(n) \le G(n')$ for every $n' \in P_b$, then $n_i > 0$ for every $i$.

Under the hypothesis, $b = Am$ has a positive entry, so $P_b$ does not contain $0$ and every $n \in P_b$ has $n_{\mathrm{tot}} > 0$.

## Remarks

The source's claims beyond the statement above. Powers and Paolucci show, first for the Helmholtz energy at fixed temperature and volume (§III.A, eqs. (52) and (53), p. 852) and then for the Gibbs energy at fixed temperature and pressure (§III.B, p. 853), that the derivative of the energy along a change with $dn_q > 0$ tends to $-\infty$ as $n_q \to 0$, so that the boundary of the physical region carries no local minimum. They take such changes to exist (§II.A, eq. (5), p. 849) and do not state the hypothesis on the point $m$, which this page adds.

## Depends on

- [Gibbs energy of an ideal-gas mixture](gibbs-energy-of-an-ideal-gas-mixture.md)

## Proof depends on

None.

## Sources

- J. M. Powers and S. Paolucci, "Uniqueness of chemical equilibria in ideal mixtures of ideal gases", *American Journal of Physics* 76 (2008), no. 9, pp. 848–855, §II, p. 848, and §II.A, eqs. (1) and (5), p. 849 (fewer elements than species, the full-rank element matrix, the element balance and changes into the physical region), §III.A, eqs. (51)–(53), p. 852, and §III.B, p. 853 (no minimum of the Gibbs energy on the boundary $n_i = 0$). [Author's copy](https://academicweb.nd.edu/~powers/paper.list/ajp.pdf)
