# Tate–Lichtenbaum pairing of an elliptic curve over a finite field

For an elliptic curve over a finite field $F$ with $Q$ elements and $n\mid Q-1$, the Tate–Lichtenbaum (Frey–Rück) pairing sends $P\in E(F)[n]$ and the class of $R$ in $E(F)/nE(F)$ to $\hat t_n(P,R)=f(D_R)^{(Q-1)/n}\in\mu_n$, where $\operatorname{div}(f)=nD_P$ and $D_P,D_R$ are Galois-fixed divisors representing $P,R$ with disjoint supports.

Let $F$ be a finite field with $Q$ elements, $\overline F$ an algebraic closure, $E$ an elliptic curve over $F$, and $n\ge1$ with $n\mid Q-1$. Divisors below are divisors on $E$ over $\overline F$ that are fixed by $\operatorname{Gal}(\overline F/F)$; their points may be defined only over extensions of $F$. For $P\in E(F)[n]$ and $R\in E(F)$ choose such divisors $D_P\sim(P)-(O)$ and $D_R\sim(R)-(O)$ with disjoint supports, and $f\in F(E)^\times$ with $\operatorname{div}(f)=nD_P$. With $f(D_R)=\prod_Xf(X)^{n_X}$ for $D_R=\sum_Xn_X(X)$, which lies in $F^\times$ because $D_R$ and $f$ are Galois-fixed, the *reduced Tate–Lichtenbaum pairing* is

$$
\hat t_n(P,R)=f(D_R)^{(Q-1)/n}\in\mu_n .
$$

Its value depends only on $P$ and on $R+nE(F)$ ([the pairing does not depend on the choices](tate-lichtenbaum-pairing-is-independent-of-choices.md)), giving

$$
\hat t_n:E(F)[n]\times E(F)/nE(F)\longrightarrow\mu_n .
$$

Equivalently, the unreduced pairing $t_n(P,R)=f(D_R)\cdot(F^\times)^n\in F^\times/(F^\times)^n$ is well defined, and $z\mapsto z^{(Q-1)/n}$ is an isomorphism $F^\times/(F^\times)^n\to\mu_n$. One may take $D_P=(P)-(O)$, so that $f$ is the Miller function $f_{n,P}$ up to a constant; then $D_R$ must avoid the support of $(P)-(O)$, which is $\{O,P\}$ for $P\ne O$ and empty for $P=O$ (where $f$ is constant and the value is $1$), and for $P\ne O$ a choice $D_R=(R+S)-(S)$ with $S$ rational need not exist, for instance on $y^2=x^3+2x^2+2$ over $\mathbb{F}_3$, whose rational points are $O$ and $P=(2,0)$, with $n=2$ and $R=P$, where both rational points are excluded. For a curve over $\mathbb{F}_q$ and $n$ prime to $q$, one takes $F=\mathbb{F}_{q^k}$ with $k=k(q,n)$ the embedding degree, so that $n\mid Q-1$.

## Depends on

- [Miller functions](miller-functions.md)
- [Embedding degree](../embedding-degree-and-pairing-attacks/embedding-degree.md)
- [Divisors on a curve](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/divisors-on-a-curve/curve-divisor.md)
- [Order of an element at a place](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/place/ord.md)
- [Evaluation of a divisor against a function](../../../../../AlgebraicGeometry/algebraic-curves/divisors-on-curves/evaluation-of-curve-divisors/eval.md)
- [Quotient group](../../../../../GroupTheory/group-basics/quotient-group.md)
- [Group homomorphisms](../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)
- [The Tate–Lichtenbaum pairing does not depend on the choices](tate-lichtenbaum-pairing-is-independent-of-choices.md)

## Proof depends on

None.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press, 2012, doi:10.1017/CBO9781139012843; numbering from the author's extended and corrected version 2.0 chapters, <https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html>, Section 26.3, equation (26.2), Lemma 26.3.2 with its footnotes, and Section 26.3.2.
- P. Bruin, "The Tate pairing for Abelian varieties over finite fields", *Journal de Théorie des Nombres de Bordeaux* 23(2):323–328, 2011, doi:10.5802/jtnb.764; numbering from the author's version, <http://pub.math.leidenuniv.nl/~bruinpj/tate-pairing.pdf>, Section 1 (the Frey–Rück pairing for $n\mid\#k-1$).
- G. Frey and H.-G. Rück, "A remark concerning $m$-divisibility and the discrete logarithm in the divisor class group of curves", *Mathematics of Computation* 62(206):865–874, 1994, doi:10.1090/S0025-5718-1994-1218343-6; read in the publisher's PDF through its [archived copy of 24 January 2022](https://web.archive.org/web/20220124230337/https://www.ams.org/journals/mcom/1994-62-206/S0025-5718-1994-1218343-6/S0025-5718-1994-1218343-6.pdf), Section 1, "Notation" and "Theorem" (p. 866): the pairing $\{D,E\}_{0,m}=f(E)$ for divisors $D$ and $E$ without common points and $\operatorname{div}(f)=mD$.
