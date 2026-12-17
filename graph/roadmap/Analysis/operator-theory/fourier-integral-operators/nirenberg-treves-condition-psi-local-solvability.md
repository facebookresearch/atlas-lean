# Nirenberg–Treves condition ($\Psi$) and local solvability of principal-type operators

For a classical pseudodifferential operator $P \in \Psi^m_{\mathrm{cl}}(X)$ of principal type with possibly complex-valued homogeneous principal symbol $p$, the Nirenberg–Treves sign-change condition ($\Psi$) governs local solvability in $\mathcal{D}'$ at a point $x_0 \in X$: Hörmander and Moyer proved it necessary, and Dencker proved it sufficient when the fibre derivative $\partial_\xi p$ does not vanish at characteristic points near $x_0$ and solvability is asked for data in a space of finite codimension.

**Condition ($\Psi$).** The principal symbol $p$ satisfies condition ($\Psi$) on an open set $U \subseteq X$ if for every nonvanishing smooth function $q \in C^\infty(T^*U \setminus 0; \mathbb{C} \setminus \{0\})$, the imaginary part $\operatorname{Im}(qp)$ never changes sign from negative to positive along an oriented null bicharacteristic of $\operatorname{Re}(qp)$.

**Local solvability.** $P$ is locally solvable at $x_0$ if there is a subspace of finite codimension in $C^\infty(X)$ such that for every $f$ in it there is $u \in \mathcal{D}'(X)$ with $Pu = f$ in a neighbourhood of $x_0$.

**Sufficiency (Dencker).** Let $P$ be of principal type, meaning that the Hamilton field of $p$ and the radial field are linearly independent wherever $p = 0$ on $T^*X \setminus 0$. If $\partial_\xi p \ne 0$ at every point of $T^*X \setminus 0$ over a neighbourhood of $x_0$ where $p = 0$, and $p$ satisfies condition ($\Psi$) on that neighbourhood, then $P$ is locally solvable at $x_0$, with a loss of at most two derivatives in $L^2$-Sobolev spaces relative to the elliptic estimate.

**Necessity (Hörmander, Moyer).** If $P$ is of principal type in the same sense and locally solvable at $x_0$, then $p$ satisfies condition ($\Psi$) on a neighbourhood of $x_0$.

The condition on $\partial_\xi p$ cannot be dropped from the sufficiency statement, nor replaced by $dp \ne 0$. On $\mathbb{R}^2$ the operator $x_1 D_2 - x_2 D_1$ has a real principal symbol with $dp \ne 0$ off the zero section, so it satisfies condition ($\Psi$), but $\partial_\xi p = 0$ at the origin. Near the origin $Pu = f$ has no solution when $f$ is a nonnegative radial function with $f(0) > 0$, because the transpose of the operator annihilates radial test functions. A subspace of finite codimension still contains a nonzero radial polynomial, for which the same argument applies, so restricting the data does not help.

## Expansion

1. **Symplectic normal form.** Justify elliptic multiplication and the homogeneous canonical transformation reducing the adjoint to $D_t+iF(t,x,D_x)$. Account for the lower-order terms and the orientation of the sign condition in the resulting evolution model.
2. **Necessity (Hörmander–Moyer).** Construct approximate adjoint quasimodes concentrated near an oriented negative-to-positive sign change and show that they contradict the a priori estimate implied by local solvability.
3. **Sufficiency (Dencker).** The truncated signed distance, its time monotonicity, the scale $H_1$, and the parameter-one weight $m_1$ are treated separately. Establish the spatial Lipschitz estimate for the signed distance, define the adapted Weyl–Hörmander metric as $H_1$ times the Euclidean phase-space metric in the chosen coordinates, and prove its admissibility and symbol estimates. Give the Beals–Fefferman comparison and Calderón–Zygmund localization with the parameter-dependent weights. Use time monotonicity to prove Dencker’s endpoint bound (Proposition 5.7) for each phase-space point $w$ and all real $a\le b$:

$$
\sup_{a\le t\le b}m_1(t,w)\le m_1(a,w)+m_1(b,w)+\delta_0(b,w)-\delta_0(a,w).
$$

Construct the bounded correction enforcing a time-derivative lower bound, develop Wick quantization and its positivity estimates, and prove the lower bounds that give the multiplier estimate. Justify stability under lower-order perturbations and localization, then derive the solvability conclusion with a loss of two derivatives relative to the elliptic estimate.

In the passage to the base-local conclusion, account for the precise scope of Dencker’s Theorem 1.1: the paper defines principal type by independence of the Hamilton and radial fields at characteristic points, imposes the additional condition $\partial_\xi p\ne 0$ at characteristic points near the base point for its local estimate, and defines local solvability at a compact set using a finite-codimensional class of smooth data.

## Depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)

## Proof depends on


- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)
- [Fefferman–Phong inequality](../pseudodifferential-calculus/fefferman-phong-inequality.md)
- [Dencker’s truncated signed distance](dencker-signed-distance.md)
- [Time monotonicity of Dencker’s signed distance](dencker-signed-distance-monotone.md)
- [Dencker’s adapted metric scale](dencker-metric-scale.md)
- [Dencker’s time weight at parameter one](dencker-temporal-weight.md)

## Sources

- Nils Dencker, "The resolution of the Nirenberg–Treves conjecture", *Annals of Mathematics* **163** (2006), 405–444, [DOI: 10.4007/annals.2006.163.405](https://doi.org/10.4007/annals.2006.163.405).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Chapter XXVI (Section 26.4), [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
