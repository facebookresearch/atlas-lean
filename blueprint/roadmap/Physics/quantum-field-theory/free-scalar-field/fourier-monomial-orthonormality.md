# Fourier monomials are orthonormal on the unit torus

One Fourier mode can be extracted without contamination from any other mode. The normalization is fixed by the measure: here the torus has total volume one.

**Theorem.** Let $D$ be a finite index type and let $T=(\mathbb R/\mathbb Z)^D$ with product Haar probability measure $d\theta$. For every integer multi-index $j:D\to\mathbb Z$ set $\chi_j(\theta)=\prod_{a\in D}\exp(2\pi i j_a\theta_a)$, using any real representatives of the circle coordinates. The family of classes $[\chi_j]$ in $L^2(T,d\theta;\mathbb C)$ is orthonormal. Equivalently, for all $j,h:D\to\mathbb Z$,

$$
\int_T\overline{\chi_j(\theta)}\,\chi_h(\theta)\,d\theta=\delta_{jh}.
$$

## Box normalization

For the periodic cube of side $L>0$, write $x=L\theta$, so its volume measure is $d^3x=L^3d\theta$. For $k=2\pi j/L$ the normalized box wave is $b_k(x)=L^{-3/2}\chi_j(\theta)$. The two factors $L^{-3/2}$ in its inner product cancel $L^3$ from the measure. Thus $\int\overline{b_k}b_p\,d^3x=\delta_{kp}$, whereas the corresponding *unnormalized* inner product is $\int_{T_L^3} e^{i(p-k)\cdot x}\,d^3x=L^3\delta_{kp}$. Neither identity needs a mass or a momentum cutoff.

## Source

- Mathlib, [orthonormality of multivariate Fourier monomials](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L230 "UnitAddTorus.orthonormal_mFourier"); Michael Dine, [*Free Scalar Fields*, §1, calculation after Eq. (6)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for the box convention.
