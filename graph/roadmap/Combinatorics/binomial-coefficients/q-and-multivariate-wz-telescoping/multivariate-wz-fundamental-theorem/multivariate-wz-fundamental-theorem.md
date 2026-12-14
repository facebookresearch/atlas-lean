# Wilf–Zeilberger fundamental theorem for multivariate hypergeometric sums

Every multivariate proper hypergeometric term $F(n, \mathbf{k})$ satisfies a nontrivial $\mathbf{k}$-free recurrence with rational multi-index telescoping certificates $L(n, S_n) F = \sum_{r=1}^{d} \Delta_{k_r}(R_r F)$, so that compactly supported multisums are P-recursive.

Let $K$ be a field of characteristic $0$, let $d \ge 1$, and let $F(n, \mathbf{k})$ be a [multivariate proper hypergeometric term](multivariate-proper-hypergeometric-term.md) over $K$, with $\mathbf{k} = (k_1, \dots, k_d)$. Then there are:

1. a nonzero linear difference operator $L(n, S_n) = \sum_{j=0}^{J} a_j(n)\, S_n^{j}$ with coefficients $a_j \in K[n]$ free of $k_1, \dots, k_d$;
2. rational functions $R_1, \dots, R_d \in K(n, k_1, \dots, k_d)$, defining hypergeometric mates $G_r(n, \mathbf{k}) = R_r(n, \mathbf{k})\, F(n, \mathbf{k})$ extended across removable singularities;

such that, on the generic domain of $F$,

$$
L(n, S_n)\, F(n, \mathbf{k}) = \sum_{r=1}^{d} \Delta_{k_r} G_r(n, \mathbf{k}), \qquad \Delta_{k_r} G_r(n, \mathbf{k}) = G_r(n, \dots, k_r + 1, \dots) - G_r(n, \mathbf{k}).
$$

When $F(n, \cdot)$ and every $G_r(n, \cdot)$ have finite support in $\mathbb{Z}^d$ for each $n \ge 0$, summing over $\mathbf{k} \in \mathbb{Z}^d$ gives the certified homogeneous recurrence $L(n, S_n) S(n) = 0$ for the multisum $S(n) = \sum_{\mathbf{k} \in \mathbb{Z}^d} F(n, \mathbf{k})$, so $S$ is P-recursive.

## Depends on

- [Multivariate proper hypergeometric term](multivariate-proper-hypergeometric-term.md)
- [Creative telescoping pair (Z-pair)](../../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)

## Proof depends on

- [Multivariate Sister Celine theorem on k-free recurrences](multivariate-sister-celine-k-free-recurrence.md)
- [Shift-ideal decomposition of a k-free operator](k-free-operator-shift-ideal-decomposition.md)
- [Multivariate finite-support telescoping](multivariate-finite-support-telescoping.md)

## Expansion

The three proof prerequisites give the theorem in order: the multivariate Sister Celine theorem produces a nontrivial $\mathbf{k}$-free annihilating operator $P(n, S_n, \mathbf{S_k})$ of $F$; the shift-ideal decomposition splits it as $L(n, S_n) + \sum_r (S_{k_r} - 1) Q_r$ and turns the annihilation into the telescoped identity, the mates being $-Q_r F$, which are rational multiples of $F$ because $F$ is hypergeometric in each index; and the finite-support telescoping sums that identity. What remains, and what keeps this page a node, is the degenerate case $L = P(n, S_n, \mathbf{1}) = 0$. For $d = 1$ minimality settles it: $P = (S_k - 1)Q$ with $PF = 0$ makes $QF$ free of $k$, and a first-order operator in $S_n$ applied to $Q$ annihilates $F$ with a smaller $S_k$-degree (*A = B*, Theorem 6.2.1). For $d \ge 2$ that argument fails, since $PF = 0$ gives only $\sum_r \Delta_{k_r}(Q_r F) = 0$, from which no shorter annihilator follows. So the expansion still owes one page: from a nontrivial $\mathbf{k}$-free annihilator of $F$, one obtains a nontrivial *certificate recurrence*, an annihilator $S_0(n, S_n) + \sum_{r} (S_{k_r} - 1) Q_r$ whose principal part $S_0$ is nonzero, where the delta parts $Q_r$ may carry the summation variables, their coefficients lying in $K(n)[\mathbf{k}]$ rather than in the $\mathbf{k}$-free algebra. Wegschaider proves exactly that, by dividing successively by the $S_{k_r} - 1$ with a noncommutative trick that left-multiplies by falling factorials of $k_r$, and records that the point was neglected in Wilf and Zeilberger's paper; write the page from his Theorem 3.2 and list it here under `## Proof depends on`. Keep the "generic domain" of the identity explicit, since the certificates have poles.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (Theorem 4.1, §4), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §4.5 (the $r$-variate generalization and Theorem 4.5.1) and §6.2, Theorem 6.2.1 with its proof (the one-variable passage from a $k$-free recurrence to a telescoped identity, and the nontriviality of its $k$-free part, credited there to Graham, Knuth and Patashnik), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- K. Wegschaider, *Computer Generated Proofs of Binomial Multi-Sum Identities*, Diploma Thesis, RISC Linz (1997), §3.2: Theorem 3.2 and the paragraph before it (the certificate recurrence with nonzero principal part, and the remark that this point was neglected in Wilf and Zeilberger's paper), and the note after Corollary 3.3 on p. 43, "A generalization of this argument to the multivariate case fails", <http://www.risc.uni-linz.ac.at/people/ppaule/theses/msc_wegschaider.pdf>.
