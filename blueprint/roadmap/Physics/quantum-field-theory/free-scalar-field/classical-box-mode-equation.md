# Klein–Gordon evolution of a finite box wave

Fourier orthogonality turns one real field equation into a family of scalar oscillator equations. Reality relates the complex amplitudes at opposite momenta.

**Lemma.** Take the [massive periodic box modes](box-mode-data.md). For each $k\in K$ let $q_k:\mathbb R\to\mathbb C$ be twice continuously differentiable, with $q_{-k}(t)=\overline{q_k(t)}$ for every $t$. Put $\varphi(t,x)=\sum_{k\in K}q_k(t)b_k(x)$. Then $\varphi$ is real-valued, and

$$
(\partial_t^2-\Delta_x+m^2)\varphi=0\text{ everywhere}
\quad\Longleftrightarrow\quad
\forall k\in K,\ \forall t\in\mathbb R,\quad \ddot q_k(t)+\omega_k^2q_k(t)=0.
$$

Here $\Delta_x=\sum_{j=1}^3\partial_{x_j}^2$ acts on a periodic lift. The coefficients $q_k$ are classical amplitudes, not ladder operators.

## Proof

Conjugate the finite sum and reindex by $k\mapsto-k$ to get reality, including a real coefficient for $k=0$ if present. Differentiating term by term gives the residual $\sum_k (\ddot q_k+\omega_k^2q_k)b_k$. If the mode equations hold, this sum vanishes. Conversely, at each time integrate the residual against $\overline{b_p}$ over the box. Orthonormality leaves just the $p$th coefficient, with no volume factor because the waves use $V^{-1/2}$. No completeness theorem or interchange of an infinite sum and a derivative is needed.

## Depends on

- [Periodic box data](box-mode-data.md)

## Proof depends on

- [Periodic box data](box-mode-data.md)
- [Fourier monomials are orthonormal on the unit torus](fourier-monomial-orthonormality.md)

## Sources

- David Tong, *Quantum Field Theory*, [§2.1, Eqs. (2.79)–(2.82)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1), for the Fourier oscillator equation and dispersion relation.
- Michael Dine, [*Free Scalar Fields*, §1, Eqs. (2)–(3) and the box orthogonality calculation before Eq. (7)](https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf). Restricting to a finite sign-symmetric set lets each direction of the equivalence be checked coefficient by coefficient.
