# Weil pairing on an elliptic curve

For $n$ prime to the characteristic, the Weil pairing $e_n$ on the $n$-torsion of an elliptic curve is a bilinear, alternating and non-degenerate pairing into the $n$-th roots of unity, and, for $P$ of order $n$, $e_n(P,Q)=1$ exactly when $P$ and $Q$ generate a cyclic group.

Let $E$ be an elliptic curve over a field $k$ with origin $O$, let $n\ge1$ be an integer prime to the characteristic of $k$, let $E[n]$ be the $n$-torsion of $E$ over an algebraic closure $\bar k$, and let $\mu_n\subset\bar k^\times$ be the group of $n$-th roots of unity. For $P,Q\in E[n]$ choose [divisors](../../algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md) $D_P$ and $D_Q$ on $E$ with disjoint supports that are linearly equivalent to $(P)-(O)$ and $(Q)-(O)$, for instance $D_P=(P+T)-(T)$ for a point $T\notin\{O,Q,-P,Q-P\}$ and $D_Q=(Q)-(O)$. Then $nD_P$ and $nD_Q$ are principal; let $f_P$ and $f_Q$ be functions on $E$ with $\operatorname{div}f_P=nD_P$ and $\operatorname{div}f_Q=nD_Q$ (scaling $f_P$ or $f_Q$ does not change the value below, since $D_P$ and $D_Q$ have degree $0$: Galbraith, Exercise 26.1.1). The *Weil pairing* is

$$
e_n(P,Q)=\frac{f_P(D_Q)}{f_Q(D_P)},
$$

with functions [evaluated at divisors](../../algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md); its value does not depend on the choices and lies in $\mu_n$.

**Theorem.** The Weil pairing $e_n:E[n]\times E[n]\to\mu_n$ is

- bilinear: $e_n(P+Q,R)=e_n(P,R)\,e_n(Q,R)$ and $e_n(P,Q+R)=e_n(P,Q)\,e_n(P,R)$;
- alternating: $e_n(P,P)=1$ and $e_n(P,Q)=e_n(Q,P)^{-1}$;
- non-degenerate: if $P\ne O$ then $e_n(P,Q)\ne1$ for some $Q\in E[n]$.

Moreover, if $P$ has order $n$ and $Q\in E[n]$, the order of $e_n(P,Q)$ in $\mu_n$ is the largest $m\mid n$ with $E[m]\subseteq\langle P,Q\rangle$; in particular $e_n(P,Q)=1$ if and only if $\langle P,Q\rangle$ is cyclic.

## Depends on

- [Divisors on a curve](../../algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Evaluation of a divisor against a function](../../algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md)

## Proof depends on

- [Weil Reciprocity](../../algebraic-curves/divisors-on-curves/evaluation-at-rational-places/weil-reciprocity.md)
- [Structure of the prime-power torsion of an elliptic curve](structure-of-prime-power-torsion.md)

## Related topics

- [The Weil pairing through a Poincaré divisor](../../../NumberTheory/arithmetic-geometry/cassels-tate-pairing/construction-of-the-cassels-tate-pairing/weil-pairing-through-a-poincare-divisor.md), the Weil pairing of an abelian variety, which the [principal polarization of an elliptic curve](../principal-polarization-of-an-elliptic-curve.md) carries to a pairing on $E[n]$; that the two definitions agree, up to sign convention, is a separate result.

## Expansion

This node bundles a definition and several theorems. Its statement still uses vocabulary without pages of its own:

- principal divisors and linear equivalence on $E$, with the Abel–Jacobi identification of $E(\bar k)$ with $\operatorname{Pic}^0(E)$ that makes $nD_P$ and $nD_Q$ principal (Sutherland, Theorem 23.17);
- the independence of the choices and the values in $\mu_n$ (Sutherland, Lemma 23.21, through [Weil reciprocity](../../algebraic-curves/divisors-on-curves/evaluation-at-rational-places/weil-reciprocity.md), Theorem 23.20).

A good expansion splits it into a definition page and one page each for bilinearity with alternation (Theorems 23.22 and 23.29), non-degeneracy (Theorem 23.29, which cites for the proof V. S. Miller, "The Weil pairing, and its efficient calculation", *Journal of Cryptology* 17 (2004), 235–261, Proposition 7, and J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106, Springer, 2009, Proposition III.8.1) and the order of $e_n(P,Q)$ (Corollary 23.31).

## Sources

- A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023, <https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf>, Definition 23.19 and Section 23.5 (the Weil pairing on an elliptic curve), Lemma 23.21, Theorem 23.22, Theorem 23.29 and Corollary 23.31.
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Chapter 26: Exercise 26.1.1, p. 573 ("Show that f(D2) is well-defined, subject to div(f) = D1, if and only if D2 has degree zero"), and equation (26.1) with footnote 1, p. 575, which defines $e_n(P,Q)=f_Q(D_P)/f_P(D_Q)$ and notes that the literature also uses its inverse; this page uses Sutherland's convention $e_n(P,Q)=f_P(D_Q)/f_Q(D_P)$, the inverse of (26.1).
