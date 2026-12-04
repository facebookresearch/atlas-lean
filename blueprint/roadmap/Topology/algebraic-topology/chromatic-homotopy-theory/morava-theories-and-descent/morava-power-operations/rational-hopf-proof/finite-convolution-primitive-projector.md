# The finite convolution projector onto rational primitives

Let H=T(omega^(q/2))⊗Q be the rational free-power Hopf algebra, with its external weight grading and coefficient ring R=E_*⊗Q. Write J=id−unit∘counit. On weight m define

$$
e=\sum_{r=1}^{m}\frac{(-1)^{r-1}}r J^{\star r},
$$

where star is convolution. Then e(H) consists of primitives, e restricts to identity on primitives, and

$$
e(xy)=e(x)\epsilon(y)+\epsilon(x)e(y).
$$

The coefficient algebra R need not be a field.

## Proof sketch

Each J vanishes on weight0, so its rfold convolution is zero on weights below r. Thus every formal-logarithm calculation is a finite one in each weight. For the coproduct, the two maps h↦h⊗1 and h↦1⊗h commute under convolution by cocommutativity and their convolution product is Delta. Taking the convolution logarithm proves Delta e(h)=e(h)⊗1+1⊗e(h). A primitive has only its first convolution term, so e(p)=p. Likewise the two characters on H⊗H given by x epsilon(y) and epsilon(x)y commute under convolution, using graded commutativity. Their product is multiplication. Taking logarithms gives the stated infinitesimal-character identity. Koszul signs are those of the graded tensor; e has internal degree0. These are finite polynomial identities over Q, not completion or field arguments.

## Depends on

- [The actual rational free-power Hopf data](../rational-hopf-models/free-power-rational-hopf-data.md)
- [The convolution algebra of Hopf-object morphisms](../rational-hopf-models/hopf-object-convolution-algebra.md)
- [Connected external weight data of a Hopf object](../rational-hopf-models/connected-external-hopf-weight-data.md)
- [The primitive submodule of the typed Hopf object](../rational-hopf-models/primitive-submodule-of-the-typed-hopf-object.md)

## Proof depends on

- [Positive-weight convolution is finite on each weight](../rational-hopf-models/positive-weight-convolution-nilpotence.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 7.3,p. 358 (arXiv v2 Proposition 7.4), the rational connected Hopf-algebra structure-theory step, expanded by its finite convolution logarithm.
