# The spectral cofiber Koszul object has the classical Koszul chain model

Let $R$ be an ordinary commutative ring, $f_1,\ldots,f_r\in R$, and let $HR$ be its Eilenberg–Mac Lane ring spectrum. Under the cellular chain equivalence $h\operatorname{Mod}_{HR}\simeq D(R)$ the finite Koszul $HR$-module on this list corresponds to the derived tensor product of the two-term complexes $[R\xrightarrow{f_i}R]$, in homological degrees $1$ and $0$. These complexes are free in each degree, so their ordinary tensor product is the exterior Koszul complex with differential given by contraction with $(f_1,\ldots,f_r)$.

## Proof sketch

The cellular chain equivalence sends HR and its scalar multiplication fi to R and the same scalar map, and preserves cofiber triangles. Tensoring the next cofiber with the preceding Koszul object is the cofiber of fi on that object. Induction therefore gives the ordinary mapping-cone tensor model; its total differential is the usual alternating Koszul differential.

## Depends on

- [The affine spectral Koszul object of a finite list](affine-spectral-koszul-object.md)
- [The classical derived category of a discrete ring compares with module homotopy theory](discrete-ring-module-homotopy-comparison.md)

## Proof depends on
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Tobias Barthel, Drew Heard and Gabriel Valenzuela, *Local duality for structured ring spectra*, Journal of Pure and Applied Algebra 222 (2018), 433–463 — [author edition](https://arxiv.org/pdf/1608.03135v2), §3 and Lemma 3.2, pp. 10–11.
- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Example 2.8, the classical Koszul input.
- A.D. Elmendorf, I. Kriz, M.A. Mandell and J.P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS (1997) — [source edition](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), Chapter IV §2, cellular chain construction, Lemma 2.3 and Theorem 2.4.
