# Change of base for marked formal group deformations

Fix a perfect field $k$ of characteristic $p$ and a one-dimensional commutative formal group $G_0/k$ of finite height $n\ge 1$. Rezk's base category $\widehat{\mathcal R}$ consists of complete local rings $R$ with residue field $\kappa_R$ of characteristic $p$, and continuous local ring homomorphisms. The [marked deformation construction](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation.md) extends to these bases without a Noetherian hypothesis or a prescribed identification $\kappa_R=k$.

For $f:R\to S$ in $\widehat{\mathcal R}$ and $\bar f:\kappa_R\to\kappa_S$ induced by $f$, extension of scalars sends a marked deformation $(G,i,\alpha)$ to $(f^*G,\bar f\circ i,\bar f^*\alpha)$. Here the marking is transported using the canonical identifications $(\bar f\circ i)^*G_0\cong\bar f^*(i^*G_0)$ and $(f^*G)_{\kappa_S}\cong\bar f^*(G_{\kappa_R})$. These identifications give the identity and composition coherences for base change, and on complete Noetherian bases this restricts to the ordinary marked deformation construction.

## Depends on

- [Marked deformation of a finite-height formal group](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §11.1 (p. 369) and the base change following Remark 11.1 (p. 370); arXiv:0902.2499v2, §§11.1 and 11.4–11.5.
