# Spherical harmonics on the round sphere

On the unit circle the frequencies $k$ and $-k$ have the same Laplace eigenvalue. On the unit sphere $S^n\subset\mathbb R^{n+1}$, $n\ge1$, the analogue of this pair is a whole space: the restrictions of the harmonic homogeneous polynomials of degree $k$. Why do these particular polynomials account for *every* mode, rather than just provide examples of eigenfunctions?

Write $Q(x)=\sum_{i=0}^n x_i^2$ and $\Delta=\sum_{i=0}^n\partial_i^2$. The variables are real; the coefficients and functions may be complex. Denote by $P_k$ the homogeneous polynomials of degree $k$, by $H_k$ the kernel of $\Delta$ in $P_k$, and by $Y_k$ the restrictions of $H_k$ to $S^n$. Use rotation-invariant **probability** measure $\sigma$ on the sphere and the pairing $\langle f,g\rangle=\int f\overline g\,d\sigma$. For $f$ smooth on the sphere, put $\widetilde f(x)=f(x/|x|)$ for $x\ne0$. The round Laplacian is $\Delta_S f=(\Delta\widetilde f)|_{S^n}$; the nonnegative operator is $-\Delta_S$.

## Which polynomials survive restriction?

Give monomials an auxiliary inner product: different monomials are orthogonal and $\|x^\alpha\|^2=\alpha!$. This is not the surface inner product. With these weights, differentiation by $x_i$ is adjoint to multiplication by $x_i$: lowering the exponent $a$ contributes the factor $a(a-1)!=a!$. Thus $\Delta:P_k\to P_{k-2}$ is adjoint to multiplication by $Q$. In finite dimension the kernel of a map is the orthogonal complement of the image of its adjoint, so

$$P_k=H_k\oplus QP_{k-2},\qquad P_j=0\quad(j<0).$$

Iterating gives a unique expansion into terms $Q^j h_{k-2j}$ with $h_{k-2j}\in H_{k-2j}$; multiplication by the nonzero polynomial $Q$ is injective. On the sphere $Q=1$. Thus a homogeneous polynomial need not restrict to a *single* harmonic mode, but every polynomial restricts to a finite sum of them. Within one degree restriction loses nothing: $h(r\omega)=r^k h(\omega)$ for $r>0$, and continuity recovers the value at the origin. Every nonempty open cap has positive measure, so two continuous restrictions equal almost everywhere are equal everywhere. Their dimensions therefore remain the same in $L^2$. Counting monomials and subtracting the dimension of $QP_{k-2}$ gives

$$d_k=\dim_{\mathbb C}Y_k=\binom{n+k}{n}-\dim P_{k-2},\qquad \dim P_j=\binom{n+j}{n}\quad(j\ge0).$$

## Eigenvalues and orthogonality

For $h\in H_k$ and $f=h|_{S^n}$, the radially constant extension is $r^{-k}h(x)$, where $r=|x|$. Homogeneity gives $x\cdot\nabla h=kh$. The product rule, $\nabla r^{-k}=-kr^{-k-2}x$ and $\Delta r^{-k}=k(k+1-n)r^{-k-2}$ give

$$\Delta(r^{-k}h)=-k(k+n-1)r^{-k-2}h.$$

At $r=1$ this identifies the eigenvalue $\lambda_k=k(k+n-1)$ of $-\Delta_S$. Different degrees are orthogonal for the surface inner product as well. For $h\in H_k$, $g\in H_\ell$, integrate $\overline g\,\Delta h-h\Delta\overline g=0$ over the unit ball. Green's identity gives zero boundary integral. The normal derivatives on the sphere are $kh$ and $\ell\overline g$ for $h$ and $\overline g$, respectively. Dividing by the surface area leaves $(k-\ell)\int_{S^n}h\overline g\,d\sigma=0$.

## Why there are no missing modes

Restricted polynomials contain the constants, separate points by the coordinates and are closed under conjugation. Stone–Weierstrass therefore gives uniform density in $C(S^n;\mathbb C)$. Uniform approximation implies $L^2$ approximation for a probability measure, and continuous functions are dense in $L^2(\sigma)$ for this finite regular measure. Since restricted polynomials are precisely the algebraic sum of the $Y_k$, the orthogonal spaces above exhaust the Hilbert space:

$$L^2(S^n,\sigma;\mathbb C)=\widehat{\bigoplus}_{k\ge0}Y_k.$$

Choose an orthonormal basis in each $Y_k$; their union is a Hilbert basis. Sums of the degree projections converge in $L^2$, not necessarily pointwise. Conversely, if a nonzero $u\in L^2$ satisfies $-\Delta_Su=\lambda u$ weakly, testing against any $f\in Y_k$ gives $(\lambda_k-\lambda)\langle u,f\rangle=0$. Here the weak equation tests $u$ against $-\Delta_S$ on smooth functions; smooth classical solutions satisfy it by integration by parts on the boundaryless sphere. Completeness leaves only one possible degree, since the $\lambda_k$ strictly increase. Every degree occurs, for example via $(x_0+i x_1)^k$, and the multiplicity is exactly $d_k$. This identifies the complete Hilbert basis and all weak eigenspaces. It does not compute the resolvent of an unbounded operator or apply $\Delta_S$ to an arbitrary $L^2$ expansion.

For $S^1$, $d_0=1$ and $d_k=2$ for $k\ge1$: $(x_0\pm i x_1)^k$ restrict to $e^{\pm ik\theta}$. For $S^2$ the count is $2k+1$. In any dimension the same proof works over $\mathbb R$ with real polynomials; the real spaces have real dimension $d_k$, and complexifying them gives the displayed complex spaces. For instance, the real circle pair is $\cos(k\theta),\sin(k\theta)$, not two additional modes on top of the complex pair.

## Depends on

- [Polynomial Laplacian over the reals](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/laplacian.md)
- [Laplace–Beltrami operator and its sign](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Squared radius polynomial](../../../RingTheory/invariant-theory/laplacian-algebras-of-polynomials/radius-sq.md)
- [Stone–Weierstrass for a conjugation-stable algebra](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- Frédéric Paulin, *Compléments de théorie spectrale et d’analyse harmonique* (2018–2019), [§2.5, pp. 117–125](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=117), especially (33), Proposition 2.28 and Theorem 2.29.
- [Continuous functions are dense in finite-exponent $L^p$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ContinuousMapDense.lean), `ContinuousMap.toLp_denseRange`, used for the passage from uniform to Hilbert-space density.
- S. Axler, P. Bourdon and W. Ramey, [*Harmonic Function Theory*, 2nd ed., Ch. 5](https://axler.net/HFT.pdf#page=82), Prop. 5.5 and Thm. 5.7 for the polynomial splitting; Prop. 5.9 and Thm. 5.12 for surface orthogonality and the Hilbert sum. M. Taylor, [*Introduction to Lie Groups*, §8.2](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/03/liegp.pdf#page=413), Prop. 8.2.1 and Cor. 8.2.8, identifies the smooth eigenspaces and the resulting basis.
- [Tau Ceti Riemannian Geometry roadmap, R8.1–2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L4791-L4890) separates the construction of polynomial modes from the converse and completeness. Its [suggested real smooth eigenfunction statement](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/Suggested.lean#L763-L783) specifies a target, not a proof.
- Tau Ceti's [harmonic restrictions and their dense span](https://github.com/TauCetiProject/TauCeti/blob/0c703d54281890e99b303ac2f25914c965a19b0a/TauCeti/Analysis/MvPolynomial/Sphere.lean#L424-L529) gives the dimension and uniform density, and density in $L^p$ for any finite Borel measure, $1\le p<\infty$, over either scalar field. Its [round-sphere eigenfunction theorems](https://github.com/TauCetiProject/TauCeti/blob/0c703d54281890e99b303ac2f25914c965a19b0a/TauCeti/Geometry/Manifold/Riemannian/Sphere/Harmonic.lean#L118-L289) give orthogonality over both fields for round volume and identify all real $C^2$ eigenfunctions. Normalising round volume to probability preserves orthogonality; an arbitrary finite measure need not.
- Physlib's [real Fischer pairing and dimension calculation](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/QuantumMechanics/Hydrogen/Degeneracy.lean#L141-L293) gives the adjoint identity, positivity and the harmonic dimension in at least two variables, including $2k+1$ in three. It concerns the finite polynomial spaces, not density on the sphere.
