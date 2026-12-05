# Sequential spectra of based spaces

A sequential spectrum consists of based compactly generated weak Hausdorff spaces $E_n$, for $n\geq 0$, and based structure maps $\sigma_n\colon S^1\wedge E_n\to E_{n+1}$. A map is a sequence of based maps $f_n$ with $f_{n+1}\sigma_n=\sigma'_n(1\wedge f_n)$.

A sequential spectrum is an $\Omega$-spectrum if each adjoint structure
map $E_n\to\Omega E_{n+1}$ is a weak homotopy equivalence, with loops
based at the constant loop.

A sequential CW spectrum has based CW levels with each $\sigma_n$ identifying $S^1\wedge E_n$ with a subcomplex. On a sequential spectrum the stable group in degree $k\in\mathbb Z$ is the direct limit of $\pi_{n+k}(E_n)$, taken over $n+k\geq 2$, with transitions given by suspension followed by $\sigma_n$.

## Depends on

- [CW complexes](../homotopy-theory/cw-complex.md)
- [Smash product of based spaces](smash-product-of-based-spaces.md)
- [Loop spaces](../homotopy-theory/based-spaces-and-maps/pointed-spaces-and-loops/loop-space.md)

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model Categories of Diagram Spectra*](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, §4 on sequential spectra, §7, Definition 7.2 for the stable homotopy groups, Corollary 9.7 for the $\Omega$-spectrum condition, and §11 for the CW convention.
