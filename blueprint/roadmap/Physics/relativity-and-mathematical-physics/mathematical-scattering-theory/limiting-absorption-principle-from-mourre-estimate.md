# Mourre's theorem and the limiting absorption principle

A Mourre positive commutator estimate on an energy interval $I$ forces eigenvalues in $I$ to be finite-dimensional and isolated, establishes the weighted resolvent bound as $\varepsilon \to 0$, and excludes singular continuous spectrum.

Let $H$ and $A$ be self-adjoint operators on a separable complex Hilbert space $\mathcal{H}$ such that $A$ is a conjugate operator for $H$ at the points of a bounded open interval $I \subset \mathbb{R}$ in Mourre's sense: $H$ and $A$ satisfy his conditions (a)–(e) (Mourre 1981, pp. 391–392), among them that $e^{iA\theta}$ leaves $D(H)$ invariant with $\sup_{|\theta| \le 1} \|H e^{iA\theta}\psi\| < \infty$ for $\psi \in D(H)$ (b), that the double commutator is bounded from $\mathcal{H}_{+2}$ to $\mathcal{H}_{-2}$ (d), and the positive commutator estimate $E_I(H)\,i[H, A]\,E_I(H) \ge \alpha E_I(H) + K$ with $\alpha > 0$ and $K$ compact (e). Write $\langle A \rangle = (1 + A^2)^{1/2}$.

**Theorem (Mourre 1981).**

1. **Virial theorem and discreteness of point spectrum:** Every eigenvalue $\lambda \in I$ of $H$ has finite multiplicity, and the set $\sigma_p(H) \cap J$ is finite for every compact subinterval $J \subset I$ (eigenvalues of $H$ cannot accumulate inside $I$).
2. **Limiting absorption principle:** For every compact subinterval $J \subset I \setminus \sigma_p(H)$, the weighted resolvent satisfies the uniform bound

$$
\sup_{\lambda \in J,\; \varepsilon \ne 0} \left\| \langle A \rangle^{-1} (H - \lambda - i\varepsilon)^{-1} \langle A \rangle^{-1} \right\|_{\mathcal{B}(\mathcal{H})} < \infty.
$$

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

- E. Mourre, "Absence of singular continuous spectrum for certain self-adjoint operators", *Communications in Mathematical Physics* 78 (1981), 391–408. https://doi.org/10.1007/BF01942331, §II, the (unnumbered) main Theorem, with the weight $|A + i|^{-1} = \langle A \rangle^{-1}$, and Propositions II.1–II.6 (II.4 is the virial theorem).
- H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, corrected 2nd printing (orig. 1987), Springer, 2008. https://doi.org/10.1007/978-3-540-77522-5, Chapter 4, §4.3.
- W. O. Amrein, A. Boutet de Monvel and V. Georgescu, *C0-Groups, Commutator Methods and Spectral Theory of N-Body Hamiltonians*, Progress in Mathematics 135, Birkhäuser, 1996. https://doi.org/10.1007/978-3-0348-7762-6, Chapter 7, §7.3 (the method of differential inequalities).
