# Two-range recovery of almost Mathieu parameters

Let $J$ be the almost Mathieu operator on $\ell^2(\mathbb Z)$ with unit bonds and diagonal $b_n=2\lambda\cos(2\pi(\theta+n\alpha))$. Assume $0<\alpha<1/2$ is irrational, $\lambda>0$, and measure phase $\theta$ in turns. The sites and time scale are known. Start at a site vector $e_i$ and measure the transition intensity

$$p_{ij}(t)=|\langle e_j,e^{-itJ}e_i\rangle|^2.$$

Here $e_i$ is the unit coordinate vector at site $i$, and the inner product of $\ell^2(\mathbb Z)$ is linear in its second entry.

For every labeled pair $j-i=d\in\{1,2\}$, retain just its Taylor coefficients of orders $2d$ and $2d+2$ at $t=0$. These data determine $\alpha$ and $\lambda$ exactly and $\theta$ modulo $1/2$. The half-turn ambiguity persists even in all-time, all-site intensities. By contrast the analogous data at separation one alone do not suffice: the different frequency $1/2-\alpha$, with coupling $\lambda\tan(\pi\alpha)$ and phase $-\theta-1/4$, gives identical nearest-neighbor coefficients. This last assertion concerns **the two specified coefficients**, not the entire nearest-neighbor time trace.

More generally, let $J e_i=a_{i-1}e_{i-1}+b_i e_i+a_i e_{i+1}$ have bounded real diagonal and bounded strictly positive bonds. For $i<j$, put $d=j-i$, $N=d+1$, $P=\prod_{h=i}^{j-1}a_h$, $B=\sum_{h=i-1}^{j}a_h^2$, and let $V_{ij}$ be the variance of $b_i,\ldots,b_j$ with equal weights $1/N$. Then

$$p_{ij}(t)=\frac{P^2t^{2d}}{(d!)^2}\left(1-\frac{V_{ij}+2B/N}{N+1}\,t^2+O_{J,i,j}(t^4)\right).$$

For a fixed integer $K\ge1$, those two coefficients for all pairs with $1\le j-i\le K$ determine exactly the bonds and the labeled squared differences $(b_i-b_j)^2$ for those separations. Write $h_i=b_{i+1}-b_i$. Among bounded real diagonals, every other diagonal giving the same coefficients is obtained by choosing a sign on each cluster of nonzero increments, multiplying the increments there by that sign, and summing the new increments from an arbitrary initial height. Clusters are the connected components on $\{i:h_i\ne0\}$ when two indices are joined if their distance is at most $K-1$; zero increments remain zero. Keep only choices whose summed diagonal is bounded in both directions. With all separations the ambiguity reduces to one sign and an additive constant on the diagonal.

## Depends on

- [Almost Mathieu operator](is-almost-mathieu-operator.md)
- [The sequence space $\ell^2(\mathbb{Z})$](ell-two.md)
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Bilateral Shift isometry](../../shift-toeplitz-hankel/bilateral-shift-on-l2-z/bilateral-shift-isometry.md)
- [Infinitesimal generator of a one-parameter unitary group](../partial-hilbert-operators/unitary-evolution-and-product-formulas/generator-of-a-one-parameter-unitary-group.md)
- [Norm of the exponential is bounded by the exponential of the norm](../../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-le-exp-norm.md)

## Expansion

A good expansion links:

- a page defining the two-sided Jacobi operator with bounded real diagonal and bounded positive bonds, and showing it is bounded and self-adjoint, using the [bilateral shift isometry](../../shift-toeplitz-hankel/bilateral-shift-on-l2-z/bilateral-shift-isometry.md) (Teschl, §2.2, Problem 2.1, for the operator);
- a page giving $\langle e_j,J^re_i\rangle$ as a sum of weighted nearest-neighbour walks from $i$ to $j$;
- a page giving $e^{-itJ}$ for a bounded self-adjoint $J$ as its norm-convergent exponential series, using [the spectral multiplication form of a bounded normal operator](../spectral-measures-and-integrals/bounded-normal-spectral-multiplication.md) and [the unitary exponential](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md);
- a page for the small-time expansion of $p_{ij}(t)$ with its coefficients of orders $2d$ and $2d+2$;
- a page showing that these coefficients up to separation $K$ determine the bonds and the squared differences $(b_i-b_j)^2$, and conversely;
- a page for the sign-cluster description of the diagonals with the same squared differences, and its all-separations case;
- a page showing that the conjugation by $e_n\mapsto(-1)^ne_n$ turns $J$ into minus the Jacobi operator with diagonal $-b$, so the two have the same intensities;
- a page for the increments $b_{n+1}-b_n$ of the [almost Mathieu](is-almost-mathieu-operator.md) diagonal, at most one of which vanishes for irrational $\alpha$;
- a page for the frequency alias $\alpha\mapsto1/2-\alpha$ at separation one.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.2, Problem 2.1, printed p. 76, for the two-sided Jacobi operator with bounded real coefficients; and §5.1, Theorem 5.1(i), printed pp. 145–146, for the evolution $e^{-itA}$ generated by a self-adjoint operator $A$, with its sign convention. The main result is derived here.
