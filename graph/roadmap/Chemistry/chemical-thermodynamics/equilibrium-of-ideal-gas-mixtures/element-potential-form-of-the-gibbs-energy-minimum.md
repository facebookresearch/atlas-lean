# Element-potential form of the Gibbs-energy minimum of an ideal-gas mixture

Take $N$ species, $T$, $p$, $p^\circ$, $R$, $\mu^\circ$ and the [Gibbs energy](gibbs-energy-of-an-ideal-gas-mixture.md) $G$ of the ideal-gas mixture as there, and $K \ge 1$ elements, the $K \times N$ matrix $A$ with entries $A_{ki} \ge 0$ in which every species contains at least one atom, a vector $b \in \mathbb{R}^K$ and the element-balance polytope $P_b = \{ n \in \mathbb{R}^N : n_i \ge 0 \text{ for every } i,\ An = b \}$ as on the page on [strictly positive minimizers](gibbs-energy-minimizers-are-strictly-positive.md). Suppose that the $K$ rows of $A$ are linearly independent and that $K < N$. Let $n \in P_b$ with $n_i > 0$ for every $i$, and write $n_{\mathrm{tot}} = \sum_i n_i$. Then $n$ minimizes $G$ on $P_b$, that is $G(n) \le G(n')$ for every $n' \in P_b$, if and only if there are real numbers $\lambda_1, \dots, \lambda_K$, the element potentials, with

$$\mu_i^\circ + RT\ln\frac{n_i\,p}{n_{\mathrm{tot}}\,p^\circ} = \sum_{k=1}^K \lambda_k A_{ki} \qquad \text{for every } i = 1, \dots, N.$$

## Remarks

The source's claims beyond the statement above. Gordon and McBride obtain this condition from a Lagrangian with one multiplier for each element balance, treating the variations of the amounts and of the multipliers as independent; their multipliers are the negatives of the $\lambda_k$ above (§2.3, eqs. (2.8)–(2.11), p. 5). Powers and Paolucci write the same condition in reduced composition variables as $\sum_i \mu_i D_{ip} = 0$, where the columns of $D$ span the null space of $A$ (§III.B, eqs. (57) and (58), p. 852), and show that a critical point away from the boundary is the global minimum (§III.A, p. 851, and §III.B, pp. 852–853).

## Depends on

- [Gibbs energy of an ideal-gas mixture](gibbs-energy-of-an-ideal-gas-mixture.md)

## Proof depends on

None.

## Sources

- S. Gordon and B. J. McBride, *Computer Program for Calculation of Complex Chemical Equilibrium Compositions and Applications. I. Analysis*, NASA Reference Publication 1311, October 1994, §2.3, eqs. (2.7)–(2.11), pp. 4–5 (minimization of the Gibbs energy under the element balance, and the Lagrange-multiplier condition). [NTRS record](https://ntrs.nasa.gov/citations/19950013764)
- J. M. Powers and S. Paolucci, "Uniqueness of chemical equilibria in ideal mixtures of ideal gases", *American Journal of Physics* 76 (2008), no. 9, pp. 848–855, §II, p. 848, and §II.A, eqs. (1)–(3), p. 849 (the full-rank element matrix with fewer elements than species), §III.A, p. 851, and §III.B, eqs. (56)–(64), pp. 852–853 (the stationarity condition and its sufficiency for the minimum). [Author's copy](https://academicweb.nd.edu/~powers/paper.list/ajp.pdf)
