# Consistency of spectral clustering

Von Luxburg, Belkin and Bousquet showed that normalized spectral clustering is consistent as the sample size grows, converging to a limit partition defined by eigenfunctions of a limit operator, whereas unnormalized spectral clustering can fail to converge.

**Theorem (von Luxburg–Belkin–Bousquet, 2008).** Let $X_1, X_2, \ldots$ be i.i.d. from a distribution $P$ on a compact metric space $\mathcal{X}$, and let $k : \mathcal{X} \times \mathcal{X} \to \mathbb{R}$ be a continuous symmetric similarity function with $k(x, y) \ge \ell > 0$ for all $x, y$. Let $d(x) = \int k(x, y)\,dP(y)$, let $L'_n$ be the normalized graph Laplacian of the similarity graph on $X_1, \ldots, X_n$ (edge weights $k(X_i, X_j)$), and let $U'$ be the limit operator on $C(\mathcal{X})$, $U'f(x) = f(x) - \int\frac{k(x, y)}{\sqrt{d(x)d(y)}}f(y)\,dP(y)$. Then:

1. (Normalized case) For every eigenvalue $\lambda \ne 1$ of $U'$ that is isolated and has multiplicity one, the corresponding eigenvalues of $L'_n$ converge to $\lambda$ almost surely, and the corresponding normalized eigenvectors, extended to functions on $\mathcal{X}$ by the source's interpolation, converge uniformly almost surely (up to sign) to an eigenfunction of $U'$. The partition produced by normalized spectral clustering converges as well under additional conditions, for example when the limit eigenfunctions used for clustering induce a population partition with no probability mass on its decision boundaries and a unique optimal clustering of their values; without such conditions, uniform convergence of eigenfunctions alone does not determine the convergence of the partition, and none is claimed.
2. (Unnormalized case) For the unnormalized Laplacian $L_n$ and its limit operator $U = M_d - S$, where $M_d$ is multiplication by $d$ and $S$ the integral operator with kernel $k$, the same convergence holds for isolated eigenvalues of multiplicity one that lie outside the range of $d$, which is the essential spectrum of $M_d$. For eigenvalues inside the range of $d$ this perturbation argument does not apply, and the source exhibits natural examples in which the corresponding eigenvectors of $L_n$ do not converge to a useful limit (they concentrate on single points); this is a failure of the guarantee in those examples, not an impossibility statement for every such eigenvalue.

## Expansion

Represent the graph Laplacians as operators on $C(\mathcal{X})$ via the empirical measure, and show that the normalized empirical operators converge to $U'$ collectively compactly, using uniform convergence of empirical degree functions and of the kernel integrals (Glivenko–Cantelli arguments for the function classes $\{k(x, \cdot)\}$, which are uniformly bounded and equicontinuous). Perturbation theory for collectively compact operator sequences gives convergence of isolated eigenvalues away from the essential spectrum and of the corresponding spectral projections, hence of the eigenvectors. For the unnormalized Laplacian, the multiplication operator $M_d$ has essential spectrum equal to the range of $d$, so eigenvalues inside it are not isolated from the essential spectrum and the argument does not apply. Transferring eigenfunction convergence to convergence of a clustering requires a separate argument: the clustering step (thresholding or $k$-means on the eigenvector coordinates) is continuous only at configurations without ties, which is why the boundary and uniqueness conditions are needed.

Key unstated prerequisites needed before this node is ready for formalization:

- Normalized and unnormalized graph Laplacians and their limit operators on $C(\mathcal{X})$.
- Collectively compact operator convergence and spectral perturbation theory.
- Glivenko–Cantelli arguments for kernel function classes.

## Depends on

None.

## Proof depends on

None.

## Sources

- U. von Luxburg, M. Belkin and O. Bousquet, "Consistency of spectral clustering", The Annals of Statistics 36(2) (2008), 555–586, [doi:10.1214/009053607000000640](https://doi.org/10.1214/009053607000000640) (main consistency theorem for normalized spectral clustering and the results for the unnormalized case).
