# The unital free E-algebra power functor

Let $E$ be commutative Morava $E$-theory. The free unital commutative
$E$-algebra on an $E$-module $M$ has underlying derived module

$$P(M)=\bigvee_{m\ge0} (M^{\wedge_E m})_{h\Sigma_m}.$$

The summand at $m=0$ is $E$. On the homotopy category of $E$-modules,
the unit of the resulting monad inserts weight one, and multiplication
substitutes finite tensor blocks via the permutation action.

## Construction

In the EKMM category, let the model of $E$ be $q$-cofibrant as a
commutative $S$-algebra and replace $M$ by a cell module. The free
commutative $E$-algebra is the wedge of the strict symmetric powers.
The map from each extended power (homotopy orbits) to the corresponding
strict symmetric power is a weak equivalence. The monad multiplication
is induced by the free/forgetful adjunction; on summands it concatenates
the labelled tensor blocks and passes to the larger permutation group.

## Depends on

- [Completed extended powers of Morava E-modules](../e-modules-and-completion/completed-e-extended-power.md)

## Proof depends on

- [EKMM cell-module models for symmetric powers](ekmm-cell-symmetric-power-comparison.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, §3.8, p. 337 (arXiv v2 §3.15).
- A. D. Elmendorf, I. Kriz, M. A. Mandell, and J. P. May, [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Mathematical Surveys and Monographs 47, American Mathematical Society, 1997, Chapter II, §4, and Chapter III, Theorem 5.1 and Corollary 5.2, for the free algebra and the cell-module comparison.
- R. R. Bruner, J. P. May, J. E. McClure, and M. Steinberger, *H∞ ring spectra and their applications*, Lecture Notes in Mathematics 1176, Springer, 1986, Chapter I, for the extended-power operations and their compositions.
