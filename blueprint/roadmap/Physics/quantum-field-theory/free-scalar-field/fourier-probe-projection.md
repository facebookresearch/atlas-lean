# The finite Fourier kernel for a spatial field probe

The field's spatial cutoff has a kernel of its own. It reproduces only the retained waves, even though it is an ordinary function of position everywhere in the box.

**Definition.** Use the [periodic box](box-mode-data.md) with volume measure $d^3x$, $V=L^3$, momenta $K=-K$, and normalized waves $b_k$. Define $D_K:T_L^3\to\mathbb C$ and $P_K:L^2(T_L^3,d^3x;\mathbb C)\to L^2(T_L^3,d^3x;\mathbb C)$ by

$$
D_K(z)=V^{-1}\sum_{k\in K} e^{ik\cdot z},\qquad
(P_Kg)(x)=\sum_{k\in K} b_k(x)\int_{T_L^3}\overline{b_k(y)}g(y)\,d^3y.
$$

The right side gives a continuous representative, independent of the representative of $g$. In particular it equals $\int_{T_L^3} D_K(x-y)g(y)\,d^3y$. There is no additional $1/V$ in this integral.

## Characterization

With this measure the $b_k$ are orthonormal: integrate each coordinate exponential over one full period. The displayed finite orthonormal expansion therefore gives the orthogonal projection onto their span. For a box wave $b_q$ at **any** lattice momentum $q$, the result is $b_q$ if $q\in K$ and zero otherwise. Opposite summands pair, so $D_K$ is real and even; $P_K$ sends real probes to real functions. The kernel does not depend on $m$.

## Depends on

- [Periodic box data](box-mode-data.md)

## Proof depends on

- [Periodic box data](box-mode-data.md)
- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

## Sources

- Michael Dine, [*Free Scalar Fields*, §1, the spatial integral between Eqs. (6) and (7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf), for Fourier orthogonality with volume $V$. Restrict its box sum to the selected modes.
- For the orthonormal expansion on the rescaled unit torus, see [Mathlib, multivariate Fourier monomials and their Hilbert basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L267-L276).
