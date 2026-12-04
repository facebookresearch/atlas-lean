# The symbol of a linear déplacement

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $E\to M$ be a locally trivial KL vector bundle and let $\xi$ be a
linear deplacement in $GL(E\to M)$ at $x$. Its anchor is
$\bar\xi(d)=t(\xi(d))$. Define the first-order linear operator by
$$
d\,D_\xi(s)=\xi(d)^{-1}\bigl(s(\bar\xi(d))\bigr)-s(x).
$$
Under the canonical annular-jet identification
$A_x^1(E)\cong T_x^*M\otimes_R E_x$, its symbol is
$$
\operatorname{sb}^1(D_\xi)(\psi\otimes e)=\psi(\bar\xi)e.
$$
The annular identification is independent of a chosen trivialization by
KL degree calculus. Define $\beta:T_xM\to\operatorname{Sb}_x^1(E,E)$ by
$\beta(v)(\psi\otimes e)=\psi(v)e$. The square
$$
\begin{array}{ccc}
A(GL(E))_x &\xrightarrow{\alpha}& T_xM\\
\downarrow D &&\downarrow\beta\\
\operatorname{Diff}_x^1(E,E)&\xrightarrow{\operatorname{sb}^1}&
\operatorname{Sb}_x^1(E,E)
\end{array}
$$
is a pullback. Neither $\beta$ nor $D$ is asserted monic without further
hypotheses; for example the zero vector bundle does not make $\beta$ monic.

## Depends on

- [Linear differential operators](linear-differential-operator.md)
- [Déplacements in groupoids](../../synthetic-lie-theory/groupoids-connections-in-groupoids-and-actions/deplacements.md)
- [The log–exp bijection between first neighbours and tangent vectors](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/log-exp-bijection.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Lemma 7.1.5, (7.1.6), (7.2.1), and Propositions 7.2.1–7.2.2.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
