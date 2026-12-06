# Bilinear discretization maps Hurwitz stability to Schur stability

For every step size $\Delta > 0$, the bilinear transform $\bar{A} = (I - \frac{\Delta}{2}A)^{-1}(I + \frac{\Delta}{2}A)$ maps every Hurwitz-stable matrix ($\operatorname{Re}(\lambda) < 0$) to a Schur-stable matrix ($|\bar{\lambda}| < 1$).

Let $N \ge 1$, let $A \in \mathbb{C}^{N \times N}$, and let $\Delta > 0$. Recall that $A$ is **Hurwitz stable** if every eigenvalue $\lambda \in \sigma(A)$ satisfies $\operatorname{Re}(\lambda) < 0$, and $\bar{A} \in \mathbb{C}^{N \times N}$ is **Schur stable** if every eigenvalue $\bar{\lambda} \in \sigma(\bar{A})$ satisfies $|\bar{\lambda}| < 1$.

1. **Invertibility.** If $A$ is Hurwitz stable, then $2 / \Delta > 0$ is not an eigenvalue of $A$, so $I_N - \frac{\Delta}{2} A$ is invertible and $\bar{A} = (I_N - \frac{\Delta}{2} A)^{-1}(I_N + \frac{\Delta}{2} A)$ is well-defined.
2. **Exact stability equivalence.** By the spectral mapping theorem, the eigenvalues of $\bar{A}$ are precisely the Cayley transforms

    $$
    \bar{\lambda} = \frac{1 + \frac{\Delta}{2} \lambda}{1 - \frac{\Delta}{2} \lambda}, \qquad \lambda \in \sigma(A).
    $$

    For every complex number $z = a + i b \in \mathbb{C}$ with $z \ne 1$,

    $$
    \left| \frac{1 + z}{1 - z} \right|^2 = \frac{(1 + a)^2 + b^2}{(1 - a)^2 + b^2} < 1 \iff (1 + a)^2 < (1 - a)^2 \iff a = \operatorname{Re}(z) < 0.
    $$

    Applying this with $z = \frac{\Delta}{2} \lambda$ proves that $\bar{A}$ is Schur stable if and only if $A$ is Hurwitz stable (assuming $2 / \Delta \notin \sigma(A)$). Consequently, bilinear discretization preserves asymptotic stability for every step size $\Delta > 0$.

## Depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)

## Proof depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)

## Sources

- R. A. Horn and C. R. Johnson, *Matrix Analysis* (2nd ed.), Cambridge University Press (2012), Theorem 1.1.6 (polynomial spectral mapping theorem, applied to the polynomial in $A$ representing $\bar{A}$). <https://doi.org/10.1017/CBO9781139020411>
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems* (2nd ed.), Texts in Applied Mathematics 6, Springer (1998), Section 5.6 (Hurwitz and convergent/Schur-stable matrices; Lemma 5.6.2). <https://doi.org/10.1007/978-1-4612-0577-7>
- A. Gu, K. Goel, and C. Ré, *Efficiently modeling long sequences with structured state spaces*, Tenth International Conference on Learning Representations (ICLR 2022), Section 2.3. <https://openreview.net/forum?id=uYLFoz1vlAC>
