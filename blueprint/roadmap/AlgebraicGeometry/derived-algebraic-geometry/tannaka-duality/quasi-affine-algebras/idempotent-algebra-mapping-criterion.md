# Maps from an idempotent algebra are uniquely determined by its acyclic fibre

Let $X$ be an fpqc-algebraic spectral stack and $A$ a commutative algebra in $D_{\mathrm{qc}}(X)$. Suppose multiplication $A\otimes_{\mathcal O_X}A\to A$ is an equivalence, equivalently either coprojection $A\to A\otimes_{\mathcal O_X}A$ is an equivalence. For every commutative algebra $T$ in $D_{\mathrm{qc}}(X)$, the space of algebra maps $A\to T$ is empty or contractible.

In particular, let $j:U\hookrightarrow X$ be a quasi-compact open immersion, regard $\mathcal O_U=j_*\mathcal O_U$ as an algebra on $X$, and put $\Gamma_Z(\mathcal O_X)=\operatorname{fib}(\mathcal O_X\to\mathcal O_U)$ for $Z=X\setminus U$. Then the space of maps $\mathcal O_U\to T$ is contractible exactly when $\Gamma_Z(\mathcal O_X)\otimes_{\mathcal O_X}T\simeq 0$, and empty otherwise.

## Proof sketch

The fold map is an equivalence, so the corresponding diagonal of the mapping space into $T$ is an equivalence. For $\mathcal O_U$, tensor its fiber triangle with $T$. If the fiber vanishes, the unit $T\to T\otimes\mathcal O_U$ is an equivalence, and the other coprojection gives an algebra map $\mathcal O_U\to T$. Conversely an $\mathcal O_U$-algebra $T$ satisfies $T\otimes\mathcal O_U\simeq T$ by idempotence, so the fiber vanishes.

## Depends on

- [Fpqc-algebraic spectral stacks](../noetherian-reconstruction-and-descent/fpqc-algebraic-spectral-stack.md)
- [Quasi-coherent infinity-category of a spectral prestack](../spectral-modules-and-quasi-coherent-sheaves/spectral-quasi-coherent-infinity-category.md)
- [Compact localization of a commutative algebra object](compact-localization-of-commutative-algebra.md)
- [Commutative algebras in a symmetric monoidal infinity-category](../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/commutative-algebras/commutative-algebra-infinity-category.md)
- [Derived relative tensor product](../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/tensor-products-and-bimodules/relative-tensor-product.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../../../../CategoryTheory/higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Exactness of stable mapping spectra](../../../../CategoryTheory/higher-categories/stable-infinity-categories/mapping-spectrum-exactness.md)

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics 316 (2017), 576–612, DOI 10.1016/j.aim.2016.08.040 — [source edition](https://arxiv.org/pdf/1507.01925v1), Lemma 2.5 and the proof of Lemma 2.6, pp. 5–6.
