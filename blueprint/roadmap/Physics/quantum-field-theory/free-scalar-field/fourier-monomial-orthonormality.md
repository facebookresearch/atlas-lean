# Fourier monomials are orthonormal on the unit torus

One Fourier mode can be extracted without contamination from any other mode. The normalization is fixed by the measure: here the torus has total volume one.

**Theorem.** Let $D$ be a finite index type and let $T=(\mathbb R/\mathbb Z)^D$ with product Haar probability measure $d\theta$. For every integer multi-index $j:D\to\mathbb Z$ set $\chi_j(\theta)=\prod_{a\in D}\exp(2\pi i j_a\theta_a)$, using any real representatives of the circle coordinates. The family of classes $[\chi_j]$ in $L^2(T,d\theta;\mathbb C)$ is orthonormal. Equivalently, for all $j,h:D\to\mathbb Z$,

$$
\int_T\overline{\chi_j(\theta)}\,\chi_h(\theta)\,d\theta=\delta_{jh}.
$$

## Source

- Mathlib, [orthonormality of multivariate Fourier monomials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L230 "UnitAddTorus.orthonormal_mFourier").
