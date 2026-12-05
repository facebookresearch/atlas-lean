# Even-periodic modules as twisted parity modules

Let $E_*$ be an even-periodic coefficient ring, $E_0$ its degree-zero ring, and $\omega=E_2$ its invertible $E_0$-module. The category of $\mathbb Z$-graded $E_*$-modules with graded tensor and Koszul symmetry is equivalent as an additive tensor category to the $\omega$-twisted parity category of $E_0$-modules. It sends $M_*$ to $(M_0,M_{-1})$. When $E_*=\pi_*E$ for an even-periodic spectrum $E$, the shift $\pi_*\Sigma^q E$ corresponds to $\omega^{-q/2}$.

## Proof sketch

The even-periodic multiplication identifies $E_{2r}$ with $\omega^{\otimes r}$, with negative powers taken using the inverse line. Reconstruct a graded module from a pair $(A,B)$ by setting $M_{2r}=A\otimes\omega^{\otimes r}$ and $M_{2r-1}=B\otimes\omega^{\otimes r}$, with scalar multiplication from the comparisons $E_{2s}\otimes E_{2r}\cong E_{2(s+r)}$. The multiplication maps on any graded module give the inverse comparison in each degree. For the tensor product, reduce the degrees to $0,-1$: the odd–odd summand first has degree $-2$ and is transported to degree zero by tensoring with $\omega$. The permutation of the two odd representatives supplies the Koszul sign. The canonical multiplication comparisons in the coefficient ring give associativity and unit compatibility. For a spectrum the shift formula follows from $(\pi_*\Sigma^q E)_j=E_{j-q}$.

## Depends on

- [Coherence of the omega-twisted tensor product](omega-twisted-monoidal-coherence.md)
- [The formal odd square root of omega](odd-square-root.md)
- [Graded modules over an even-periodic coefficient ring](even-periodic-graded-module.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Example 2.4 and §2.6, p. 333 (arXiv v2 §§2.9–2.10).
