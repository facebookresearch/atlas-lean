# The Tate–Lichtenbaum pairing does not depend on the choices

The value $f(D_R)$ that defines the Tate–Lichtenbaum pairing of an elliptic curve over a finite field changes only by an $n$-th power in $F^\times$ when the divisors, the function, or the point $R$ within $R+nE(F)$ are chosen differently (Frey–Rück).

Let $F$ be a finite field with $Q$ elements, $\overline F$ an algebraic closure, $E$ an elliptic curve over $F$ with origin $O$, and $n\ge1$ with $n\mid Q-1$. Divisors are divisors on $E$ over $\overline F$, and a divisor is *Galois-fixed* if every $\sigma\in\operatorname{Gal}(\overline F/F)$ maps it to itself; its points may be defined only over extensions of $F$. Two divisors $D,D'$ are linearly equivalent, $D\sim D'$, if $D-D'$ is the divisor of a function in $\overline F(E)^\times$. For $f\in\overline F(E)^\times$ and a divisor $D=\sum_Xn_X(X)$ whose support is disjoint from that of $\operatorname{div}(f)$, write $f(D)=\prod_Xf(X)^{n_X}$.

**Theorem.** Let $P\in E(F)[n]$, and let $R,R'\in E(F)$ with $R'-R\in nE(F)$. Let $D_P$ and $D_P'$ be Galois-fixed divisors with $D_P\sim(P)-(O)$ and $D_P'\sim(P)-(O)$. Let $D_R$ and $D_R'$ be Galois-fixed divisors with $D_R\sim(R)-(O)$ and $D_R'\sim(R')-(O)$, such that $D_R$ and $D_P$ have disjoint supports and $D_R'$ and $D_P'$ have disjoint supports. Let $f,f'\in F(E)^\times$ with $\operatorname{div}(f)=nD_P$ and $\operatorname{div}(f')=nD_P'$. Then $f(D_R)$ and $f'(D_R')$ lie in $F^\times$, and

$$
f(D_R)/f'(D_R')\in(F^\times)^n,\qquad\text{equivalently}\qquad f(D_R)^{(Q-1)/n}=f'(D_R')^{(Q-1)/n}.
$$

## Depends on

- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Evaluation of a divisor against a function](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md)

## Proof depends on

- [Weil reciprocity on a curve over an algebraically closed field](weil-reciprocity-on-a-curve-over-an-algebraically-closed-field.md)
- [A function with a Galois-fixed divisor is a constant times a function over the base field](functions-with-a-galois-fixed-divisor-descend.md)
- [The Abel–Jacobi map of an elliptic curve is a group isomorphism](abel-jacobi-map-of-an-elliptic-curve.md)

## Expansion

Independence of the choices, following Galbraith's Lemma 26.3.2. Changing $D_R$ within its class by a Galois-fixed principal divisor $\operatorname{div}(h)$ with support disjoint from $D_P$, where $h$ can be taken in $F(E)^\times$ by [descent](functions-with-a-galois-fixed-divisor-descend.md), multiplies $f(D_R)$ by $f(\operatorname{div}h)=h(\operatorname{div}f)=h(D_P)^n$, an $n$-th power in $F^\times$, by [Weil reciprocity](weil-reciprocity-on-a-curve-over-an-algebraically-closed-field.md) over $\overline F$. Changing $D_P$ to $D_P+\operatorname{div}(g)$ with $g\in F(E)^\times$ replaces $f$ by $cfg^n$ with $c\in F^\times$, so $f(D_R)$ is multiplied by $c^{\deg D_R}g(D_R)^n=g(D_R)^n$, once $D_R$ avoids the supports of both representatives of $P$; to compare two arbitrary choices, first move $D_R$ within its class off the union of all supports involved and apply both comparisons. If $R'=R+[n]T$ with $T\in E(F)$, then by [the Abel–Jacobi isomorphism](abel-jacobi-map-of-an-elliptic-curve.md) over $\overline F$ the divisor $D_R'-D_R-nD_T$ is principal for any Galois-fixed $D_T\sim(T)-(O)$, chosen with support disjoint from $D_P$, and $f(nD_T)=f(D_T)^n$. Scaling $f$ by $c\in F^\times$ multiplies $f(D_R)$ by $c^{\deg D_R}=1$. The two forms of the conclusion agree because $F^\times$ is cyclic of order $Q-1$, so $z^{(Q-1)/n}=1$ exactly when $z\in(F^\times)^n$.

Frey and Rück state the theorem for the group of degree-zero divisor classes defined over $F$ of any curve over $F$ with a rational point, as part of their Theorem in Section 1, and prove it in Section 2 by lifting the curve to a local field, where the pairing is compared with Lichtenbaum's description of the Tate pairing (Propositions 2.3 to 2.5); for an elliptic curve, Galbraith's Theorems 7.9.8 and 7.9.9 identify $E(F)$ with that group through $P\mapsto(P)-(O)$. Bruin's proof of Theorem 4.1 shows that, for every choice of $F$-rational divisors $D,E$ with disjoint supports and every $f$ with $\operatorname{div}(f)=nD$, the value $f(E)^{(Q-1)/n}$ equals the Tate pairing of the classes, which depends only on the classes.

Every comparison above needs a representative of a Galois-fixed class that avoids given points. Frey and Rück assume this ("choose divisors $D_0\in\overline D_0$ and $E_0\in\overline E_0$ which are relatively coprime", Section 2, p. 872), and Galbraith's footnote 3 to Lemma 26.3.2 says that showing a rational choice exists takes "some tedious calculations"; none of the sources here proves it.

This page becomes ready once:

- a page states that, for an elliptic curve $E$ over a finite field $F$ and a finite set $S$ of points of $E(\overline F)$, every Galois-fixed divisor on $E$ is linearly equivalent to a Galois-fixed divisor whose support is disjoint from $S$, with a source that settles it (proof prerequisite; not yet stated)

## Sources

- G. Frey and H.-G. Rück, "A remark concerning $m$-divisibility and the discrete logarithm in the divisor class group of curves", *Mathematics of Computation* 62(206):865–874, 1994, doi:10.1090/S0025-5718-1994-1218343-6; read in the publisher's PDF through its [archived copy of 24 January 2022](https://web.archive.org/web/20220124230337/https://www.ams.org/journals/mcom/1994-62-206/S0025-5718-1994-1218343-6/S0025-5718-1994-1218343-6.pdf), Section 1, Examples (a), "Notation" and "Theorem" (p. 866), and Section 2, Propositions 2.3 to 2.5 and the reduction to a curve over a finite field before Proposition 2.5 (pp. 871–872).
- P. Bruin, "The Tate pairing for Abelian varieties over finite fields", *Journal de Théorie des Nombres de Bordeaux* 23(2):323–328, 2011, doi:10.5802/jtnb.764; numbering from the author's version, <http://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf>, Section 1 and Theorem 4.1 with its proof.
- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Lemma 26.3.2 with its proof and footnotes 2 and 3 (the case $D_P=D_P'=(P)-(O)$), and Theorems 7.9.8 and 7.9.9.
