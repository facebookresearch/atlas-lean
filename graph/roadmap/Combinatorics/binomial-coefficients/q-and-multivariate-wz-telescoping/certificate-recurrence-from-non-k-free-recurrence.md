# Certificate recurrences from recurrences whose coefficients carry the summation variables

Wegschaider's generalization of Sister Celine's technique drops the requirement that the ansatz be $\mathbf{k}$-free and asks only that the last remainder of the successive divisions be free of $\mathbf{k}$ and nontrivial. That is a linear condition on the unknown coefficients, so the search stays a nullspace computation, and the recurrences it finds are far smaller.

Let $R$ be a ring and let

$$
P = \sum_{i=0}^{I} \sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k})\, N^i \mathbf{K}^{\mathbf{j}}
\in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle
$$

be a nontrivial recurrence operator whose polynomial coefficients may depend on the summation variables $\mathbf{k} = (k_1, \dots, k_r)$, the sum over $\mathbf{j}$ running over a finite set of shifts.

**Theorem (Wegschaider, Theorem 3.7).** If

$$
\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k} - \mathbf{j}) \in R[n]
\quad \text{for every } i \in [0 \mathinner{.\,.} I],
$$

that is, each of these sums is free of $\mathbf{k}$, and if $\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k} - \mathbf{j}) \ne 0$ for at least one $i$, then $P$ is a nontrivial certificate recurrence in $n$ with delta parts in $\mathbf{k}$:

$$
P = \sum_{i=0}^{I} \Bigl(\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k} - \mathbf{j})\Bigr) N^i
+ \sum_{l=1}^{r} (K_l - 1)\, S_l
$$

for some $S_l \in R[n, \mathbf{k}]\langle N, \mathbf{K}\rangle$.

The principal part is read off the coefficients: it is exactly the last remainder of the successive divisions by $K_1 - 1, \dots, K_r - 1$, which in one summation variable the identity

$$
\sum_{i, j} a_{i, j}(n, k) N^i K^j
= (K - 1) \sum_{i} \sum_{j} \sum_{l > j} a_{i, l}(n, k + j - l)\, N^i K^j
+ \sum_{i} \Bigl(\sum_j a_{i, j}(n, k - j)\Bigr) N^i
$$

makes explicit. So the conditions of the theorem are conditions on the unknowns $a_{i, \mathbf{j}}$ alone: requiring each $\sum_{\mathbf{j}} a_{i, \mathbf{j}}(n, \mathbf{k} - \mathbf{j})$ to be free of $\mathbf{k}$ is a system of homogeneous linear equations over $K(n)$, obtained by equating to zero the coefficients of the nonconstant monomials in $\mathbf{k}$, and the nontriviality is the requirement that the solution not make every principal coefficient vanish. This is why the search for a certificate recurrence is a nullspace computation over $K(n)$ on a structure set, and the certificates $S_l$ are obtained from the solution by the divisions, so that any nontrivial solution yields an identity that can be verified as a rational-function identity.

**What this does not give.** The theorem is a sufficient condition on an operator, not an existence statement: the source records that for its two generalizations of Sister Celine's technique there is no existence theory, that the criterion available for $\mathbf{k}$-free recurrences, counting the equations against the unknowns, fails here, because a solution of the linear system need not have a nontrivial principal part, and so that there is no guarantee that a simpler certificate recurrence will be found. Termination of the search over growing structure sets is guaranteed only through the $\mathbf{k}$-free route, by [certificate recurrences from $\mathbf{k}$-free recurrences](certificate-recurrence-from-k-free-recurrence.md) and the [Wilf–Zeilberger fundamental theorem](multivariate-wz-fundamental-theorem.md); the source reports that its implementations solved dozens of examples beyond the reach of Sister Celine's technique.

## Depends on

- [Structure sets and the associated polynomial of a multivariate proper hypergeometric term](structure-sets-and-the-associated-polynomial.md)
- [Certificate recurrences from k-free recurrences](certificate-recurrence-from-k-free-recurrence.md)
- [Proper hypergeometric terms](../wilf-zeilberger-creative-telescoping/proper-hypergeometric-term.md)

## Proof depends on

None.

## Sources

- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC, Johannes Kepler University Linz, May 1997, [PDF](http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf), Section 3.5 and Subsection 3.5.1, Theorem 3.7 with the display preceding it and the remarks on the lack of an existence theory.
- R. Lyons, P. Paule and A. Riese, *A computer proof of a series evaluation in terms of harmonic numbers*, Appl. Algebra Engrg. Comm. Comput. 13 (2002), 327–333, [DOI](https://doi.org/10.1007/s00200-002-0110-4), Section 2, which uses the resulting MultiSum algorithm.
- C. Koutschan, *A fast approach to creative telescoping*, Math. Comput. Sci. 4 (2010), 259–266, [DOI](https://doi.org/10.1007/s11786-010-0055-0), Section 1, which surveys Wegschaider's multivariate extension.
