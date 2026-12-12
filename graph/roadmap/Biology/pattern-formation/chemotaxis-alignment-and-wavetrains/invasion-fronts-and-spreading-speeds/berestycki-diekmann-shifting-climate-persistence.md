# Berestycki-Diekmann-Nagelkerke-Zegeling theorem on whether a species can keep pace with a shifting climate

A population whose favourable habitat moves at climate speed $c$ persists if and only if the shifted principal eigenvalue $\lambda(0) + c^2/4$ is negative, giving an explicit critical climate speed $2\sqrt{-\lambda(0)}$.

Let $f \in C^1(\mathbb{R} \times [0, \infty))$ with $f(x, 0) = 0$, $u \mapsto f(x, u)/u$ decreasing, $f(x, u) < 0$ for large $u$, and $\limsup_{\lvert x\rvert \to \infty} \partial_u f(x, 0) < 0$. Consider $u_t = u_{xx} + f(x - ct, u)$ on $\mathbb{R}$ with $c \ge 0$, and let $\lambda(0)$ be the generalized principal eigenvalue of $-\phi'' - \partial_u f(x, 0)\phi$ on $\mathbb{R}$.

**Theorem (Berestycki–Diekmann–Nagelkerke–Zegeling 2009).** Under the hypotheses above the principal eigenvalue of the moving-frame operator $-\phi'' - c\phi' - \partial_u f(x, 0)\phi$ is $\lambda(c) = \lambda(0) + c^2/4$, and the population persists, converging to a positive solution traveling at speed $c$, if and only if

$$
\lambda(0) + \frac{c^2}{4} < 0 \iff c < c_{\mathrm{crit}} = 2\sqrt{-\lambda(0)} \quad (\text{when } \lambda(0) < 0) ;
$$

otherwise every bounded nonnegative solution tends to zero. The identity for $\lambda(c)$ follows from the substitution $\phi = e^{-cx/2}\psi$.

## Depends on

None.

## Proof depends on

- [Courant–Fischer min–max, lower-bound form](../../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moving-frame reformulation of the forced-speed problem
2. Generalized principal eigenvalue and the shift lambda(c) = lambda(0) + c^2/4
3. Persistence and extinction dichotomy via sub- and super-solutions

## Sources

- [H. Berestycki, O. Diekmann, C. J. Nagelkerke and P. A. Zegeling, *Can a Species Keep Pace with a Shifting Climate?*, Bull. Math. Biol. 71 (2009), 399-429](https://doi.org/10.1007/s11538-008-9367-5)
