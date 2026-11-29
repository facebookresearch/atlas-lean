# Fibrewise criterion of flatness over a locally Noetherian base

Let $S$ be a locally Noetherian scheme, $X$ and $Y$ schemes locally of finite type over $S$ and
$f \colon X \to Y$ a morphism over $S$, with $X$ flat over $S$. Then $f$ is flat if and only if, for
every point $s \in S$, the base change $f_s \colon X_s \to Y_s$ of $f$ to the fibres over $s$ is
flat.

Flatness of $f_s$ follows from that of $f$, as $f_s$ is the base change of $f$ along $Y_s \to Y$.
Conversely, on affine opens $\operatorname{Spec} B \to \operatorname{Spec} A \to
\operatorname{Spec} R$ the rings $A$ and $B$ are Noetherian, $B$ is flat over $R$ and the maps
$\kappa(\mathfrak p) \otimes_R A \to \kappa(\mathfrak p) \otimes_R B$ are flat. At a prime
$\mathfrak q$ of $B$ over $\mathfrak p$, localizing these maps gives the closed fibres of the local
rings $R_{\mathfrak p} \to A_{\mathfrak q \cap A} \to B_{\mathfrak q}$, so the
[Noetherian case](fibrewise-criterion-of-flatness-noetherian-case.md) makes $B_{\mathfrak q}$ flat
over $A_{\mathfrak q \cap A}$.

## Depends on

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flatness

## Proof depends on

- [Fibrewise criterion of flatness for Noetherian local rings](fibrewise-criterion-of-flatness-noetherian-case.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: More on Morphisms, Theorem 37.16.2
  (Tag 039C), whose global form this is over a locally Noetherian base; Algebra, Lemma 10.99.15
  (Tag 00MP).
