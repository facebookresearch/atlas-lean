# Mourre's theorem and the limiting absorption principle

A Mourre positive commutator estimate on an energy interval $I$ forces eigenvalues in $I$ to be finite-dimensional and isolated, establishes the weighted resolvent bound as $\varepsilon \to 0$, and excludes singular continuous spectrum.

Let $H$ and $A$ be self-adjoint operators on a separable complex Hilbert space $\mathcal{H}$ such that $H \in C^2(A)$ and $A$ satisfies a Mourre estimate $E_I(H)\,i[H, A]\,E_I(H) \ge \alpha E_I(H) + K$ ($\alpha > 0$, $K$ compact) on a bounded open interval $I \subset \mathbb{R}$. Write $\langle A \rangle = (1 + A^2)^{1/2}$.

**Theorem (Mourre 1981).**

1. **Virial theorem and discreteness of point spectrum:** Every eigenvalue $\lambda \in I$ of $H$ has finite multiplicity, and the set $\sigma_p(H) \cap J$ is finite for every compact subinterval $J \subset I$ (eigenvalues of $H$ cannot accumulate inside $I$).
2. **Limiting absorption principle:** For every compact subinterval $J \subset I \setminus \sigma_p(H)$ and every exponent $s > \frac{1}{2}$, the weighted resolvent satisfies the uniform bound

$$
\sup_{\lambda \in J,\; \varepsilon \ne 0} \left\| \langle A \rangle^{-s} (H - \lambda - i\varepsilon)^{-1} \langle A \rangle^{-s} \right\|_{\mathcal{B}(\mathcal{H})} < \infty,
$$

and the weighted resolvent boundary values as $\varepsilon \downarrow 0$ exist in operator norm and are continuous (indeed Hölder continuous) in $\lambda \in J$.
3. **Absence of singular continuous spectrum:** The singular continuous spectrum of $H$ in $I$ is empty:

$$
\sigma_{\mathrm{sc}}(H) \cap I = \emptyset.
$$

The proof uses the differential inequality method for the dissipative modified resolvent $G_\varepsilon(z) = (H - i\varepsilon M - z)^{-1}$ with $M = E_I(H)\,i[H, A]\,E_I(H)$.

## Depends on

- [Mourre conjugate operator and positive commutator estimate](mourre-positive-commutator-estimate.md)

## Proof depends on

- [Mourre conjugate operator and positive commutator estimate](mourre-positive-commutator-estimate.md)
- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](../unbounded-spectral-theory-and-hamiltonians/weyl-essential-spectrum-invariance-unbounded.md)

## Sources

- E. Mourre, "Absence of singular continuous spectrum for certain self-adjoint operators", *Communications in Mathematical Physics* 78 (1981), 391–408. https://doi.org/10.1007/BF01942331, §II, Theorems II.1, II.2, and II.4 (virial theorem, finite multiplicity, and limiting absorption principle).
- H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, corrected 2nd printing (orig. 1987), Springer, 2008. https://doi.org/10.1007/978-3-540-77522-5, Chapter 4, §4.3, Theorems 4.9 and 4.12 (Mourre's theorem and absence of singular continuous spectrum).
- W. O. Amrein, A. Boutet de Monvel and V. Georgescu, *C0-Groups, Commutator Methods and Spectral Theory of N-Body Hamiltonians*, Progress in Mathematics 135, Birkhäuser, 1996. https://doi.org/10.1007/978-3-0348-7762-6, Chapter 7, §7.4, Theorem 7.4.1 (limiting absorption principle for $C^2(A)$ operators).
