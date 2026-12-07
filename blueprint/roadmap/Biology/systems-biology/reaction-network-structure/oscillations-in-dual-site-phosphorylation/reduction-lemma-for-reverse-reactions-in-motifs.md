# Reduction lemma for reverse reactions in motifs

This page concerns mass-action networks that contain a Michaelis–Menten-type motif $X_1+X_2\rightleftharpoons X_3\to c+\delta X_2$. It asks how removing the reverse reaction $X_3\to X_1+X_2$ of this motif affects the reduced characteristic polynomials of the Jacobian at positive steady states, and so whether Hopf bifurcations can be ruled out on the smaller network.

**Setting.** A mass-action reaction network $G$ has species $X_1,\dots,X_n$ with concentrations $x_1,\dots,x_n$. Its complexes are non-negative integer combinations of species. Its reactions are $\sum_i\alpha_{ij}X_i\to\sum_i\beta_{ij}X_i$ with rate constants $\kappa_j>0$, for $j=1,\dots,r$. The source complex of a reaction is its reactant and the target complex is its product. A species is a catalyst of a reaction when it has the same coefficient in the reactant and in the product. The stoichiometric matrix is $N=(\beta_{ij}-\alpha_{ij})$ and the reactant matrix is $B=(\alpha_{ij})$. The dynamics are $\dot x=N\operatorname{diag}(\kappa)x^B$, where $(x^B)_j=\prod_i x_i^{\alpha_{ij}}$.

**Convex parameters.** The extreme matrix $E\in\mathbb{R}^{r\times m}$ has as columns the extreme vectors that generate the cone $\ker(N)\cap\mathbb{R}^r_{\ge 0}$. For $h\in\mathbb{R}^n_{>0}$ and $\ell\in\mathbb{R}^m_{>0}$, the Jacobian of $G$ in convex parameters is $J(h,\ell)=N\operatorname{diag}(E\ell)B^\top\operatorname{diag}(h)$. When $E$ has no zero row, these matrices are exactly the Jacobian matrices of the system at positive steady states, over all positive rate constants. With $s=\operatorname{rk}(N)$, the characteristic polynomial factors as $\det(zI_n-J(h,\ell))=z^{n-s}\,p_{(h,\ell)}(z)$. The monic polynomial $p_{(h,\ell)}$ of degree $s$ is the reduced characteristic polynomial. The same construction for another network $G'$, with its own matrices $N',B',E'$ and parameters $(h,\ell')$, gives its reduced characteristic polynomials $p'_{(h,\ell')}$. A (simple) Hopf bifurcation occurs at a positive steady state when a single pair of complex-conjugate eigenvalues of the Jacobian crosses the imaginary axis as one parameter varies.

**Assumptions.** The network $G$ satisfies:

- (A1) $G$ contains a motif $X_1+X_2\rightleftharpoons X_3\to c+\delta X_2$ with $X_1,X_2,X_3$ distinct species, $\delta\in\{0,1\}$ and $c$ a complex;
- (A2) $X_3$ appears in no other reaction;
- (A3) $c$ does not involve $X_1$, $X_2$ or $X_3$;
- (A4) $X_1$ is not a reactant of any reaction outside the motif;
- (A5) if other reactions involve $X_2$: (a) when $\delta=1$, any reaction outside the motif with $X_2$ in its product has $X_2$ as a catalyst and does not have $X_1$ in its product; (b) when $\delta=0$, reactions outside the motif have $X_2$ only in their products.

**Lemma.** Let $G$ be a mass-action network satisfying (A1)–(A5), and let $G'$ be $G$ with the reverse reaction $X_3\to X_1+X_2$ removed. Then every reduced characteristic polynomial of the Jacobian of $G$ in convex parameters $(h,\ell)$ is also one of $G'$; hence if no reduced characteristic polynomial of $G'$ has a pair of purely imaginary roots, neither $G$ nor $G'$ admits a Hopf bifurcation.

## Expansion

In convex parameters, the Jacobian is a polynomial in the steady-state coordinates $h$ and the extreme-ray coefficients $\ell$. The reduction shows that reverse reactions of the form $X_3\to X_1+X_2$ in such motifs do not create imaginary roots, so it suffices to treat irreversible versions.

## Sources

- E. Feliu, N. Kaihnsa, "Network reduction and absence of Hopf bifurcations in dual phosphorylation networks with three intermediates", *Studies in Applied Mathematics* 157(3) (2026), e70268, Theorem 3.4 and Corollary 3.5, <https://doi.org/10.1111/sapm.70268> (preprint arXiv:2405.16179).
