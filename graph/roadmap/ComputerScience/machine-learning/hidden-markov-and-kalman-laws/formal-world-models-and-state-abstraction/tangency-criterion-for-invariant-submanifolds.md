# Tangency criterion for invariant submanifolds and conservation laws

A closed (properly embedded) smooth submanifold $\mathcal{M} \subseteq U$ is invariant under the flow of a smooth vector field $f$ on $U$ if and only if $f(x) \in T_x \mathcal{M}$ at every $x \in \mathcal{M}$, characterizing exact conservation laws in continuous-time world models.

Let $U \subseteq \mathbb{R}^n$ be open, let $f : U \to \mathbb{R}^n$ be a smooth ($C^\infty$) vector field defining the ODE $\dot{x} = f(x)$, and let $\mathcal{M} \subseteq U$ be a **closed** (properly embedded) smooth submanifold of dimension $k \in \{0, \dots, n\}$.

1. **Submanifold invariance.** Every maximal integral curve of $f$ in $U$ starting at $x_0 \in \mathcal{M}$ remains in $\mathcal{M}$ on its entire maximal interval of existence in $U$ if and only if $f(x) \in T_x \mathcal{M}$ for every $x \in \mathcal{M}$. (Without closedness of $\mathcal{M}$ in $U$, an integral curve tangent to $\mathcal{M}$ can exit through the relative boundary $\overline{\mathcal{M}} \setminus \mathcal{M}$ in finite time, staying in $\mathcal{M}$ only for short time.)

2. **Conservation-law form.** In particular, if $H : U \to \mathbb{R}^{n - k}$ is smooth and $c \in \mathbb{R}^{n - k}$ is a regular value of $H$ so that $\mathcal{M} = H^{-1}(c)$ is a closed embedded smooth submanifold with $T_x \mathcal{M} = \ker DH(x)$, then $\mathcal{M}$ is flow-invariant if and only if

$$
DH(x)\, f(x) = 0 \qquad \text{for all } x \in H^{-1}(c),
$$

and $H$ is a first integral of $\dot{x} = f(x)$ on $U$ if and only if $DH(x)\, f(x) = 0$ for all $x \in U$.

## Depends on

- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)
- [Control barrier functions keep the safe set forward invariant](../../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/control-barrier-functions-keep-the-safe-set-forward-invariant.md)

## Proof depends on

- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)

## Sources

- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218, Springer, 2013, Chapter 9 (Corollary 9.18, invariance of integral curves on embedded submanifolds). <https://doi.org/10.1007/978-0-387-21752-9>
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving Algorithms for Ordinary Differential Equations*, 2nd ed., Springer, 2006, Chapter IV.1 (first integrals and invariant manifolds). <https://doi.org/10.1007/3-540-30666-8_2>
