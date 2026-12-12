# Kirrmann-Schneider-Mielke theorem on the validity of the Ginzburg-Landau modulation approximation

Near the onset of a finite-wavenumber Turing instability, modulated patterns of the Swift–Hohenberg equation are approximated by the real Ginzburg–Landau equation with error $O(\varepsilon^{3/2})$ on the natural time scale $O(\varepsilon^{-2})$.

Let $0 < \varepsilon \le 1$ and consider the Swift–Hohenberg equation $\partial_t u = -(1 + \partial_x^2)^2 u + \varepsilon^2 u - u^3$ for $x \in \mathbb{R}$. Let $A(T, X)$ be a solution of the Ginzburg–Landau equation $\partial_T A = 4\partial_X^2 A + A - 3\lvert A\rvert^2 A$ on $[0, T_0]$, bounded with its derivatives up to order four by $C_1$, and let $\psi(t, x) = \varepsilon A(\varepsilon^2 t, \varepsilon x) e^{ix} + \text{c.c.}$

**Theorem (Kirrmann–Schneider–Mielke 1992).** Under the hypotheses above, for all $C_1, T_0 > 0$ there exist $\varepsilon_0, C > 0$ such that for $0 < \varepsilon < \varepsilon_0$ the solution $u$ with $u(0) = \psi(0)$ exists on $[0, T_0/\varepsilon^2]$ and

$$
\sup_{0 \le t \le T_0/\varepsilon^2} \ \sup_{x \in \mathbb{R}} \ \lvert u(t, x) - \psi(t, x) \rvert \le C \varepsilon^{3/2} .
$$

Since $\psi$ itself has size $O(\varepsilon)$, the approximation captures the leading-order dynamics; the result extends to systems with cubic nonlinearities and a Turing-type critical spectrum.

## Depends on

None.

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiple-scale ansatz and derivation of the Ginzburg–Landau coefficients from the Swift–Hohenberg symbol
2. Residual estimates for an improved approximation in uniformly local Sobolev spaces
3. Energy estimate for the error and Gronwall closure on the $O(\varepsilon^{-2})$ time scale

## Sources

- [P. Kirrmann, G. Schneider and A. Mielke, *The validity of modulation equations for extended systems with cubic nonlinearities*, Proc. Roy. Soc. Edinburgh Sect. A 122 (1992), 85-91](https://doi.org/10.1017/S0308210500020989)
