# The primitive submodule of the typed Hopf object

For the commutative and cocommutative Hopf object H in C_R^omega, define its primitive object P(H) as the kernel of

$$
\Delta-(h\mapsto h\otimes1)-(h\mapsto1\otimes h):H\to H\otimes_\omega H.
$$

The two unit maps include the unitors and the specified unit eta. The kernel is computed componentwise as R-modules and retains internal parity and external weight. Connectedness gives P(H)[0]=0.

## Proof sketch

All three maps are R-linear and preserve the external-weight total. Thus their kernel is a parity/weight submodule. On weight zero, Delta sends r to r times(1 tensor1), while the two unit terms sum to2r times(1 tensor1); their difference is minusr. Hence no nonzero weight zero element is primitive. No field hypothesis is needed.

## Depends on

- [The fixed braided Hopf-object model](braided-hopf-object-model.md)
- [Connected external weight data of a Hopf object](connected-external-hopf-weight-data.md)
- [The rational twisted coefficient category](rational-twisted-coefficient-category.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), §7.1–§7.3,pp. 357–358,primitive kernels of the free-power Hopf algebra; generic model from the actual module tensor.
- J. Milnor and J. Moore, On the Structure of Hopf Algebras, Annals81(1965)211–264. — [source edition](https://doi.org/10.2307/1970615), §1.1pp212–213 and§2.1pp217–218, algebra/coalgebra constructor diagrams overfixedcommutativeK. The primitive kernel here is theactualR-linear Rezk kernel; no field-onlystructuretheorem is used.
