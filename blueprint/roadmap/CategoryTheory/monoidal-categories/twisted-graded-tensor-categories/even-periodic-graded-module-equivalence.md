# Even-periodic modules as twisted parity modules

Let $E_*$ be an even-periodic coefficient ring, $E_0$ its degree-zero ring, and $\omega=E_2$ its invertible $E_0$-module. The category of $\mathbb Z$-graded $E_*$-modules with graded tensor and Koszul symmetry is equivalent as an additive tensor category to the $\omega$-twisted parity category of $E_0$-modules. It sends $M_*$ to $(M_0,M_{-1})$, and $\pi_*\Sigma^qE$ to $\omega^{-q/2}$.

## Proof sketch

Multiplication by the invertible degree-two line reconstructs $M_{2r}=M_0\otimes\omega^r$ and $M_{2r-1}=M_{-1}\otimes\omega^r$. The tensor formulas are obtained by reducing degrees to $0,-1$: two odd representatives contribute degree $-2$, hence the extra $\omega$ factor. Koszul interchange gives the negative odd-odd symmetry. The inverse reconstruction and degreewise comparison verify equivalence and tensor compatibility.

## Depends on

- [Coherence of the omega-twisted tensor product](omega-twisted-monoidal-coherence.md)
- [The formal odd square root of omega](odd-square-root.md)
- [E-infinity realization of Lubin–Tate theory](../../../Topology/algebraic-topology/chromatic-homotopy-theory/morava-theories-and-descent/morava-theory-constructions/spectral-realizations-and-actions/morava-e-infinity-realization.md)
- [Module over a semiring](../../../Algebra/modules/module.md)

## Proof depends on

- [Ordinary full-ring additive tensor category](../../../Algebra/categories-of-algebraic-structures/modules/ordinary-module-tensor-category/module-category-additive-tensor.md)
- [Full graded module datum](../../../Algebra/modules/graded-module-constructions/graded-module-over-commutative-base.md)
- [Inverse parity reconstruction](../../../Algebra/modules/graded-module-constructions/periodic-graded-module-reconstruction.md)
- [Balanced tensor and Koszul parity comparison](../../../Algebra/modules/graded-module-constructions/periodic-graded-tensor-parity-comparison.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Examples §2.5 and §2.6, p. 333 (arXiv v2 §§2.9–2.10)..
