# Quillen codimension inclusions vanish on K-groups

Let $A$ be the semilocalization at finitely many primes of a smooth finite-type
algebra over any field. For $p,n\ge 0$, let $\mathcal M^p(A)$ be the exact
category of coherent $A$-modules supported in codimension at least $p$. The
inclusion $\mathcal M^{p+1}(A)\hookrightarrow\mathcal M^p(A)$ induces the zero map
on Quillen $K_n$.

## Proof sketch

Work on a smooth domain component $R$. An object of $\mathcal M^{p+1}(R)$ is
killed by a nonzero divisor $t$ and, as an $R/tR$-module, lies in
$\mathcal M^p(R/tR)$. Apply geometric presentation to obtain $B\subset R$, and set
$B'=R/tR$ and $C=R\otimes_B B'$. The map $R\to C$ is finite, and $C$ is smooth
of relative dimension one over $B'$ at the points over the semilocal primes.
The multiplication map $C\to B'$ is the section algebra map. Its kernel $I$ is
locally free of rank one near that finite set: on the section use the smooth
relative curve, and off the section $I$ is the unit ideal. Trivialize there
and shrink along the finite map to choose $f\in R$ outside all the selected
primes such that $I_f\cong C_f$ and $C_f$ is flat over $B'$.

The characteristic short exact sequence of exact functors from
$\mathcal M^p(B')$ to $\mathcal M^p(R_f)$ sends $M$ to

$$
0\longrightarrow I_f\otimes_{B'}M\longrightarrow C_f\otimes_{B'}M
\longrightarrow M_f\longrightarrow 0.
$$

Flat pullback and finite pushforward give the codimension bounds. The first
two functors are naturally isomorphic after choosing $I_f\cong C_f$, so
additivity for the short exact sequence makes the last functor zero on
$K_n$. Filtered colimits in the neighborhoods and divisors give the claim for
$A$. Empty divisors and zero-dimensional components give no higher
codimension terms.

## Depends on

- [Quillen G-theory of a noetherian scheme](../quillen-g-theory.md)

## Proof depends on

- [Quillen geometric presentation over an arbitrary field](quillen-geometric-presentation-lemma.md)
- [The characteristic exact-functor sequence](quillen-characteristic-exact-functor-sequence.md)
- [Flat pullback preserves codimension support](coherent-support-flat-pullback.md)
- [Finite pushforward preserves codimension on equal-dimensional schemes](coherent-support-finite-pushforward.md)
- [Quillen K-groups commute with filtered exact-category colimits](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/quillen-exact-k-filtered-colimits.md)
- [Waldhausen additivity before Morita normalization](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/raw-waldhausen-additivity.md)
- [Quillen and Waldhausen K-theory of an exact category agree](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/exact-quillen-waldhausen-comparison.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Theorem 5.11 and its proof, including Lemma 5.12 and the sequence (*) on printed pp. 133–134.
- C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter V, Theorem 9.6 and Proposition 9.6.1.
