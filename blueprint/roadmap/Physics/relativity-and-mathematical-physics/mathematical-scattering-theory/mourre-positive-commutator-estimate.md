# Mourre conjugate operator and positive commutator estimate

A self-adjoint operator $A$ satisfies a Mourre estimate for $H$ on an energy interval $I$ when the localized commutator $E_I(H) i[H, A] E_I(H)$ is strictly positive modulo a compact error.

Let $H$ and $A$ be self-adjoint operators on a separable complex Hilbert space $\mathcal{H}$ (inner product conjugate-linear in the first variable). Fix $z \in \rho(H)$ and consider the unitary group $e^{isA}$ ($s \in \mathbb{R}$).

1. **Regularity class $C^k(A)$:** The operator $H$ belongs to $C^k(A)$ ($k = 1, 2$) if the map $s \mapsto e^{isA} (H - z I)^{-1} e^{-isA}$ is $k$-times strongly continuously differentiable in $\mathcal{B}(\mathcal{H})$. For $H \in C^1(A)$, the commutator form $i[H, A] = i(HA - AH)$ defines a bounded operator from $D(H)$ to $D(H)^*$ (and from $D(H)$ to $\mathcal{H}$ when $e^{isA} D(H) \subseteq D(H)$ and $[H, A]$ is $H$-bounded); for $H \in C^2(A)$, the double commutator $[[H, A], A]$ is similarly controlled.
2. **Mourre positive commutator estimate:** Given a bounded open interval $I \subset \mathbb{R}$ with spectral projection $E_I(H)$, $A$ satisfies a **Mourre estimate** for $H$ on $I$ if $H \in C^2(A)$ and there exist a constant $\alpha > 0$ and a compact operator $K$ on $\mathcal{H}$ such that

$$
E_I(H)\, i[H, A]\, E_I(H) \ge \alpha\, E_I(H) + K.
$$

If $K = 0$, the estimate is called a **strict Mourre estimate** on $I$. For the free Laplacian $H_0 = -\Delta$ on $L^2(\mathbb{R}^d)$ and the dilation generator $A = \frac{1}{2i}(x \cdot \nabla + \nabla \cdot x)$, the exact commutator identity $i[H_0, A] = 2H_0$ gives a strict Mourre estimate on every interval $I = (a, b)$ with $0 < a < b < \infty$ and $\alpha = 2a$.

Here the Mourre estimate assumes $H \in C^2(A)$. Mourre's own definition of a conjugate operator, his conditions (a)–(e), is the hypothesis of the limiting absorption page.

## Depends on

- [Stone's theorem on one-parameter unitary groups](../unbounded-spectral-theory-and-hamiltonians/stone-theorem-unitary-groups.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Stone's theorem on one-parameter unitary groups](../unbounded-spectral-theory-and-hamiltonians/stone-theorem-unitary-groups.md)

## Sources

- E. Mourre, "Absence of singular continuous spectrum for certain self-adjoint operators", *Communications in Mathematical Physics* 78 (1981), 391–408. https://doi.org/10.1007/BF01942331, the definition of a conjugate operator in the opening section, conditions (a)–(e), of which (e) is the positive commutator estimate.
- H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators with Application to Quantum Mechanics and Global Geometry*, corrected 2nd printing (orig. 1987), Springer, 2008. https://doi.org/10.1007/978-3-540-77522-5, Chapter 4, §4.1 (Putnam's theorem and the Mourre estimate).
- W. O. Amrein, A. Boutet de Monvel and V. Georgescu, *C0-Groups, Commutator Methods and Spectral Theory of N-Body Hamiltonians*, Progress in Mathematics 135, Birkhäuser, 1996. https://doi.org/10.1007/978-3-0348-7762-6, Chapter 6, §6.2 and Chapter 7, §7.2 ($C^k(A)$ regularity classes and the Mourre estimate).
