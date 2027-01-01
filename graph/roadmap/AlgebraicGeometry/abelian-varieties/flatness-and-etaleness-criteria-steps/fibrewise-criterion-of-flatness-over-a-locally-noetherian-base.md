# Fibrewise criterion of flatness for locally Noetherian schemes

Let $S$ be a scheme, $X$ and $Y$ locally Noetherian schemes over $S$ and $f \colon X \to Y$ a
morphism over $S$, with $X$ flat over $S$. Then $f$ is flat if and only if, for every point
$s \in S$, the base change $f_s \colon X_s \to Y_s$ of $f$ to the fibres over $s$ is flat. The base
$S$ need not be locally Noetherian. The first assertion of the Stacks project's Lemma 37.16.3, where
$S$ is locally Noetherian and $X$ and $Y$ are locally of finite type over $S$, is the special case
in which $X$ and $Y$ are locally Noetherian for that reason.

**Proof sketch.** Flatness of $f_s$ follows from that of $f$, as $f_s$ is the base change of $f$ along $Y_s \to Y$.
Conversely, on affine opens $\operatorname{Spec} B \to \operatorname{Spec} A \to
\operatorname{Spec} R$ the rings $A$ and $B$ are Noetherian ($R$ need not be), $B$ is flat over $R$ and the maps
$\kappa(\mathfrak p) \otimes_R A \to \kappa(\mathfrak p) \otimes_R B$ are flat. At a prime
$\mathfrak q$ of $B$ over $\mathfrak p$, localizing these maps gives the closed fibres of the local
rings $R_{\mathfrak p} \to A_{\mathfrak q \cap A} \to B_{\mathfrak q}$, so the
[Noetherian case](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md) makes $B_{\mathfrak q}$ flat
over $A_{\mathfrak q \cap A}$.

## Expansion

Statement prerequisites:

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md), for flatness

Proof prerequisites:

- [Fibrewise criterion of flatness, Noetherian case](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  More on Morphisms, Lemma 37.16.3 (Tag 039D) and Theorem 37.16.1 (Tag 039B), for "if"; Morphisms,
  Lemma 29.26.8 (Tag 01U9), for "only if"; Algebra, Lemma 10.99.15 (Tag 00MP).
