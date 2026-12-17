# Operators determined by square-integrable kernels

Let $(X,\mu)$ and $(Y,\nu)$ be σ-finite measure spaces. Each $K\in L^2(X\times Y,\mu\otimes\nu;\mathbb C)$ determines a compact operator $T_K:L^2(Y,\nu;\mathbb C)\to L^2(X,\mu;\mathbb C)$ by

$$(T_K f)(x)=\int_Y K(x,y)f(y)\,d\nu(y) \qquad(\mu\text{-almost every }x).$$

The assignment is linear in $K$. It is norm-decreasing for the operator norm and isometric for the Hilbert–Schmidt norm: $\|T_K\|_{\mathrm{op}}\leq \|T_K\|_{\mathrm{HS}}=\|K\|_2$. In particular, two square-integrable kernels give the same operator exactly when they are equal as product-measure classes.

## Expansion

- Choose a product-measurable representative of $K$. Its rows belong to $L^2(Y,\nu)$ for $\mu$-almost every $x$, and $\int_X\|K(x,\cdot)\|_2^2\,d\mu(x)=\|K\|_2^2$.
- For each measurable representative of $f\in L^2(Y,\nu)$, the displayed integral converges absolutely on the square-integrable rows and is bounded there in modulus by $\|K(x,\cdot)\|_2\|f\|_2$. With value zero on the exceptional rows it gives a measurable representative. Changing either $K$ or $f$ on a null set of its own measure leaves the output class unchanged.
- The formula defines a bounded complex-linear map with $\|T_K\|_{\mathrm{op}}\leq\|K\|_2$. The constant is optimal: the kernel $1$ on the square of a one-point probability space induces the identity.
- Finite sums of separated kernels $a(x)b(y)$ are dense in the product $L^2$. To see this, exhaust $X$ and $Y$ by increasing sets of finite measure. On each resulting product block, the closed span of rectangle indicators contains every measurable-set indicator: it contains indicators of finite disjoint unions of rectangles, and the sets whose indicators it contains form a monotone class. Indeed, for nested sets in the block the squared $L^2$ distance of their indicators is the measure of their difference. The rectangle algebra generates the product σ-algebra. For a set of finite product measure, its indicator is the $L^2$ limit of its restrictions to these blocks. Density of simple functions now gives the claim. Each separated kernel gives a map of rank at most one, so the operator-norm bound yields finite-rank approximations to $T_K$ and hence compactness.
- For any Hilbert basis $(e_i)_{i\in I}$ of the input space, $\sum_{i\in I}\|T_K e_i\|_2^2=\|K\|_2^2$, with the sum interpreted as the supremum of finite subsums. Write $h(T)$ for the square root of this sum. For finite $F\subset I$, the sum of $|(T_K e_i)(x)|^2$ over $F$ is the squared norm of the projection of $\overline{K(x,\cdot)}$ onto the span of those basis vectors, for almost every $x$. It is at most $\|K(x,\cdot)\|_2^2$. Integrate this **finite** sum and then take the supremum to get $h(T_K)\leq\|K\|_2$.

    For the reverse bound, first write a finite separated sum as $S(x,y)=\sum_{j=1}^m u_j(x)\overline{v_j(y)}$ with the $u_j$ orthonormal, by choosing an orthonormal basis for the span of the output factors. Thus $\|S\|_2^2=\sum_j\|v_j\|_2^2$. With $\langle v,f\rangle=\int_Y\overline v f\,d\nu$, the coefficient of $u_j$ in $T_S e_i$ is $\langle v_j,e_i\rangle$. Finite coordinate projections approximate each $v_j$ in norm because the basis has dense span. Parseval therefore gives $\sum_i|\langle v_j,e_i\rangle|^2=\|v_j\|_2^2$. There are only finitely many $j$, so summing yields $h(T_S)=\|S\|_2$. The triangle inequality for $h$ follows from the finite sums defining it. Consequently $|h(T_K)-h(T_S)|\leq h(T_{K-S})\leq\|K-S\|_2$. Taking separated sums tending to $K$ proves the identity for the integral operator already constructed, without assuming that $I$ is countable. Applying the identity to a difference proves uniqueness of the kernel class.

## Depends on

- [σ-finite measures](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [The space of almost-everywhere classes with finite $L^p$ norm](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Density of simple functions](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md): for $p=2$ it suffices to approximate indicators of sets of finite product measure.
- [Continuity of measures from below and above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md): nested indicators converge in $L^2$ on each finite block, and the block restrictions exhaust a set of finite measure.
- [Finite coordinate projections as sums of rank-one projections](../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/basis-approximation/proj-eq-sum-rank-one.md): the squared norm of a finite projection is the corresponding finite sum of squared coefficients.
- [Contractivity of finite coordinate projections](../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/basis-approximation/proj-bounds.md): bound those sums by the squared norm of the projected vector before integrating.
- [Compactness of a norm limit of sums of rank-one maps](../../compact-and-fredholm/finite-rank-approximation-of-compact-operators/finite-rank-closure/topological-closure-finite-rank-submodul.md): each separated kernel gives a map of rank at most one, and the target $L^2$ space is complete.
- [Hölder's inequality for nonnegative functions](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the case $p=q=2$ bounds the row integral.
- [A product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): apply it to $|K|^2$ to recover the kernel norm from row norms.

## Sources

- Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf), 2018–2019, §1.4, example (3), pp. 36–37 (row estimate, boundedness and compactness).
- Paul Garrett, [*Operators on Hilbert spaces*](https://www-users.cse.umn.edu/~garrett/m/real/notes_2016-17/08a-ops_on_Hsp.pdf), 24 February 2017, §§6.1–6.6, pp. 6–9 (two measure spaces, Hilbert bases, the two norms, finite-rank approximation and completion of the product measure).
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Graduate Studies in Mathematics 99, AMS, 2009, §6.3, pp. 139–140, (6.8)–(6.17) (finite-rank approximation and the norm identity for operators on one $L^2$ space).
- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/MIRA.pdf), Springer, online version of 12 June 2026, §5A, 5.13 and 5.17, pp. 121–123 (rectangle algebra and monotone class theorem); §5B, 5.28 and 5.32, pp. 129–132 (sections and iterated integrals); §7A, exercise 17, p. 200 (simple-function density); §8C, 8.57 and 8.63(c), pp. 241–245 (Bessel and Parseval for an arbitrary index set).
