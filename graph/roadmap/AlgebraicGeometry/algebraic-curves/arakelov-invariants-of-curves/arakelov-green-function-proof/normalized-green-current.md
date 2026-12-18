# Solving the normalized Poisson equation for a current

Let $X$ be a compact connected Riemann surface and $\mu$ a smooth
$(1,1)$-form with $\int_X\mu=1$. Forms and currents may be complex.
For every degree-two current $T$ on $X$ there is exactly one degree-zero
current $S$ such that

$$
LS=T-T(1)[\mu],\qquad S(\mu)=0.
$$

Here $L=d*d$ is the conformal Laplacian and $1$ denotes the constant
function. On any open set where $T$ is represented by a smooth two-form,
$S$ is represented by a smooth function.

Write $G_\mu T=S$. There is a unique smooth kernel $g_\mu$ off the diagonal
of $X\times X$, with an integrable logarithmic singularity there, representing
this operator on smooth two-forms $\phi$: the function representing
$G_\mu[\phi]$ is

$$
P\longmapsto \int_{X\setminus\{P\}}g_\mu(P,Q)\,\phi(Q).
$$

The kernel is complex-valued in this notation and real for real $\mu$.

## Depends on

- [The conformal Laplacian on functions and currents](conformal-laplacian-on-currents.md)

## Proof depends on

- [Hodge decomposition theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/hodge-decomposition-theorem.md), for the Green operator on smooth forms
- [Harmonic forms and elliptic regularity of the Hodge Laplacian](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/bochner-and-hodge-theory/harmonic-forms-and-elliptic-regularity.md), for regularity and the harmonic kernel

## Expansion

The analytic inputs in Bruin's proof include the compatible
metric of Lemma 2.1, local elliptic regularity for currents (Theorem 1.1),
the harmonic projection and Green operator on currents with their duality
relations (Theorem 1.3), and the degree-zero and top-degree criteria in
Corollaries 1.2 and 1.6.

## Sources

- P. Bruin, [*Green functions on Riemann surfaces and an application to Arakelov theory*](https://www.math.leidenuniv.nl/~pbruin/scriptie.pdf), Leiden MSc thesis (2006), §2, Theorem 2.2 and the note on reality that follows it, pp. 11-12; §1, Theorems 1.1 and 1.3 and Corollaries 1.2 and 1.6, pp. 7-8; Lemma 2.1, p. 10.
