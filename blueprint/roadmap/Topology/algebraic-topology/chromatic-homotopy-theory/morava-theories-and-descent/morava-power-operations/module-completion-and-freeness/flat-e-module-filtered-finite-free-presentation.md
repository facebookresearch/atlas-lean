# Flat E-modules are filtered finite-free homotopy colimits

An $E$-module $M$ is flat iff it is equivalent to $\operatorname{hocolim}_{\mathcal I}F$ for a continuous diagram of finite-free $E$-modules over a homotopy-filtered topological category $\mathcal I$.

## Proof sketch

Choose a small full topological subcategory of the slice over $M$ consisting
of fibrant-cofibrant representatives of all its finite-free objects.
Finite wedges over $M$ give common targets, after replacement in the slice.
For the sphere condition, the mapping space over $M$ is modeled by the
homotopy fiber of the postcomposition map into $M$. First use flatness to
factor a finite relation through a finite free graded module: a map from a
finite free module to $\pi_*M$ annihilating finitely many homogeneous elements
factors through a finite free module in which those elements are already zero.
Realize the factorization by maps from finite wedges of shifts of $E$, and
use the slice mapping fibration to choose them over $M$. This kills the
image of the sphere in the unrestricted mapping space. The remaining
homotopy-fiber obstruction comes from a class represented by a map from a
suspension of the source into $M$; adjoining that suspended source as a
finite-free summand kills the obstruction. For $S^0$ the corresponding
obstruction is the difference of the two components. This gives the
sphere-extension condition after postcomposition.

The canonical homotopy colimit maps to $M$. Filtered homotopy colimits
compute the ordinary colimit of the homotopy groups over the component
category. Every class of $\pi_*M$ is represented by a map from a shift of
$E$, and a class mapping to zero becomes zero after the same finite-relation
factorization. This proves that the comparison is an equivalence. In the
other direction the filtered colimit of the finite free homotopy modules is
flat.

## Depends on

- [Flat Morava E-modules](../e-modules-and-completion/flat-morava-e-module.md)
- [Finite-free module homotopy has a finite wedge realization](finite-free-module-wedge-realization.md)
- [A homotopy-filtered category enriched in spaces](homotopy-filtered-topological-category.md)

## Proof depends on

- [Finite-free module homotopy is an equivalence](finite-free-module-homotopy-equivalence.md)
- [The enriched finite-free slice model](enriched-finite-free-slice-model.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Proposition 3.7 and §§3.6–3.7, p. 336 (arXiv v2 Proposition 3.14).
- A. D. Elmendorf, I. Kriz, M. A. Mandell, and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, Chapter VII, §§1–4, on mapping spaces and the topological model structure on modules.
- The Stacks Project, [“Lazard’s theorem”](https://stacks.math.columbia.edu/tag/058D), Theorem 10.81.4 at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, for the algebraic finite-relation factorization.
