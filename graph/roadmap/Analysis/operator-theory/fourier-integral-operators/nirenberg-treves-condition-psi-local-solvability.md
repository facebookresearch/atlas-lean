# Nirenberg–Treves condition ($\Psi$) and local solvability of principal-type operators

For a classical pseudodifferential operator $P \in \Psi^m_{\mathrm{cl}}(X)$ of principal type with possibly complex-valued homogeneous principal symbol $p$, local solvability in $\mathcal{D}'$ at a point $x_0 \in X$ is completely characterized by the Nirenberg–Treves sign-change condition ($\Psi$), proved necessary by Hörmander and Moyer and sufficient by Dencker.

**Condition ($\Psi$).** The principal symbol $p$ satisfies condition ($\Psi$) on an open set $U \subseteq X$ if for every nonvanishing smooth function $q \in C^\infty(T^*U \setminus 0; \mathbb{C} \setminus \{0\})$, the imaginary part $\operatorname{Im}(qp)$ never changes sign from negative to positive along an oriented null bicharacteristic of $\operatorname{Re}(qp)$.

**Theorem (Hörmander–Moyer–Dencker).** Let $P \in \Psi^m_{\mathrm{cl}}(X)$ be of principal type (meaning $dp \neq 0$ wherever $p = 0$ on $T^*X \setminus 0$). Then $P$ is locally solvable at $x_0 \in X$ (there exists a neighborhood $V$ of $x_0$ such that for every $f \in C_c^\infty(V)$ there is $u \in \mathcal{D}'(V)$ solving $Pu = f$ on $V$) if and only if $p$ satisfies condition ($\Psi$) on a neighborhood of $x_0$; moreover, sufficiency yields local solvability with a loss of at most two derivatives in $L^2$-Sobolev spaces.

## Expansion

A good expansion contains:

1. **Symplectic normal form for complex principal symbols:** reduction via elliptic multiplication and canonical transformation to the evolution model $D_t + i f(t, x, D_x)$.
2. **Necessity (Hörmander–Moyer):** construction of approximate quasimodes concentrated near a sign-change from $-$ to $+$, contradicting local solvability a priori estimates.
3. **Sufficiency (Dencker 2006):** Weyl–Hörmander metrics $g$ adapted to sign-changing symbols, Beals–Fefferman / Calderón–Zygmund weight decompositions, Wick quantization, and the multiplier energy estimate with loss of two derivatives.

## Depends on

- [Real principal type operators and null bicharacteristics](real-principal-type-and-null-bicharacteristics.md)
- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)

## Proof depends on

- [Hörmander's theorem on propagation of singularities](hormander-propagation-of-singularities.md)
- [Fefferman–Phong inequality](../pseudodifferential-calculus/fefferman-phong-inequality.md)

## Sources

- Nils Dencker, "The resolution of the Nirenberg–Treves conjecture", *Annals of Mathematics* **163** (2006), 405–444, [DOI: 10.4007/annals.2006.163.405](https://doi.org/10.4007/annals.2006.163.405).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Chapter XXVI (Section 26.4), [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
