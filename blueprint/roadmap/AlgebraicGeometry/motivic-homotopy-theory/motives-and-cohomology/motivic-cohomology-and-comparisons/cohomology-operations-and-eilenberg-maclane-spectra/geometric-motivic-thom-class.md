# The canonical geometric motivic Thom class

For a rank-c vector bundle E on smooth quasi-projective X over a characteristic-zero field, use the lines projectivization P_lines(E⊕O)=P_quot(E^∨⊕O), with sigma=c1(O(−1)) for the tautological subline. Define t_E in reduced integral $H^{2c,c}(Th(E))$ as the unique relative class whose image in the cohomology of P_lines(E⊕O) is $(-\sigma)^c+\sum_{i<c}a_i\sigma^i$, with $a_i\in H^{2(c-i),c-i}(X)$, and whose restriction to P_lines(E) is zero. Its F_ell version is reduction of this integral class.

## Construction

The complement of $\mathbb P_{\mathrm{lines}}(E)$ in $\mathbb P_{\mathrm{lines}}(E\oplus\mathcal O)$ is $E$. Open excision identifies $\operatorname{Th}(E)$ with the quotient by the complement of its zero section. The inclusion of $\mathbb P_{\mathrm{lines}}(E)$ into that complement is locally $\mathbb P^{c-1}\to\mathbb P^c\setminus\{\text{point}\}$ and is an affine-line weak equivalence. Thus the projective quotient models $\operatorname{Th}(E)$. The projective-bundle theorem makes restriction onto $\mathbb P_{\mathrm{lines}}(E)$ surjective, with one relative top summand. Its uniquely normalized top coefficient constructs $t_E$. Lemma 4.2 identifies the trivial-bundle normalization as $(-\sigma)^c$. Use the projective-bundle decomposition of the dual bundle in the quotient convention.

## Depends on

- [The motivic projective-bundle formula](../motivic-cohomology-comparisons/motivic-projective-bundle-formula.md)
- [Thom](../../../../not-yet-classified/motivic-bundle-models/thom.md)

## Sources

- Voevodsky, “Reduced power operations in motivic cohomology,” Publications Mathématiques de l’IHÉS 98 (2003), 1–57 — [source edition](https://www.numdam.org/item/PMIHES_2003__98__1_0.pdf), Paragraph before Proposition 4.3, the construction of $t_E$; Lemma 4.2 gives the sign; Corollary 4.4 gives the generic-point normalization. The projectivization is by lines, as its complement is $E$.
- Mazza–Voevodsky–Weibel, Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2 (2006) — [source edition](https://www.claymath.org/library/monographs/cmim02c.pdf), Theorem 15.12 and the relative top summand.
