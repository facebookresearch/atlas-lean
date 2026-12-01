# Operators determined by square-integrable kernels

Let $(X,\mu)$ and $(Y,\nu)$ be σ-finite measure spaces. Each $K\in L^2(X\times Y,\mu\otimes\nu;\mathbb C)$ determines a compact operator $T_K:L^2(Y,\nu;\mathbb C)\to L^2(X,\mu;\mathbb C)$ by

$$(T_K f)(x)=\int_Y K(x,y)f(y)\,d\nu(y) \qquad(\mu\text{-almost every }x).$$

The assignment is linear in $K$. It is norm-decreasing for the operator norm and isometric for the Hilbert–Schmidt norm: $\|T_K\|_{\mathrm{op}}\leq \|T_K\|_{\mathrm{HS}}=\|K\|_2$. In particular, two square-integrable kernels give the same operator exactly when they are equal as product-measure classes.

## Expansion

- Choose a product-measurable representative of $K$. Its rows belong to $L^2(Y,\nu)$ for $\mu$-almost every $x$, and $\int_X\|K(x,\cdot)\|_2^2\,d\mu(x)=\|K\|_2^2$.
- For each measurable representative of $f\in L^2(Y,\nu)$, the displayed integral converges absolutely on the square-integrable rows and is bounded there in modulus by $\|K(x,\cdot)\|_2\|f\|_2$. With value zero on the exceptional rows it gives a measurable representative. Changing either $K$ or $f$ on a null set of its own measure leaves the output class unchanged.
- The formula defines a bounded complex-linear map with $\|T_K\|_{\mathrm{op}}\leq\|K\|_2$. The constant is optimal: the kernel $1$ on the square of a one-point probability space induces the identity.
- Finite sums of kernels $a(x)b(y)$ with square-integrable factors approximate $K$ in $L^2$. The associated finite-rank operators approximate $T_K$ in operator norm, hence $T_K$ is compact.
- For a Hilbert basis $(e_i)_{i\in I}$ of the input space, the sum of $\|T_K e_i\|_2^2$ over $I$ is $\|K\|_2^2$ (the sum is the supremum over finite subsums). This gives the exact Hilbert–Schmidt norm and the uniqueness of the kernel class.

## Depends on

- [σ-finite measures](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [The space of almost-everywhere classes with finite $L^p$ norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Compactness of a norm limit of sums of rank-one maps](../../../not-yet-classified/finite-rank-closure/topological-closure-finite-rank-submodul.md): each separated kernel gives a map of rank at most one, and the target $L^2$ space is complete.
- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the case $p=q=2$ bounds the row integral.
- [A product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): apply it to $|K|^2$ to recover the kernel norm from row norms.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–2019, §1.4, example (3), pp. 36–37 (row estimate, boundedness and compactness).
- Paul Garrett, [*Operators on Hilbert spaces*](https://www-users.cse.umn.edu/~garrett/m/real/notes_2016-17/08a-ops_on_Hsp.pdf), 24 February 2017, §§6.1–6.6, pp. 6–9 (two measure spaces, Hilbert bases, the two norms, finite-rank approximation and completion of the product measure).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §6.3, pp. 139–140, (6.8)–(6.17) (finite-rank approximation and the norm identity for operators on one $L^2$ space).
- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/MIRA.pdf), Springer, online version of 12 June 2026, §5B, Theorems 5.28 and 5.32, pp. 129–132 (measurability and integration of sections).
