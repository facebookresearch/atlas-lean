# Persson's theorem for the bottom of the essential spectrum

Persson's theorem characterizes the bottom $\Sigma(H) = \inf \sigma_{\mathrm{ess}}(H)$ of the essential spectrum of a Schrödinger operator $-\Delta + V$ as the supremum of ground-state energies localized outside compact sets.

Let $d \ge 1$ and let $V : \mathbb{R}^d \to \mathbb{R}$ be measurable with Persson's conditions (A) and (B): (A) $\lim_{r \to \infty} \operatorname{ess\,inf}_{|x| \ge r} V(x) > -\infty$; (B) for all $0 < \rho < r$ and $\delta > 0$ there is $M(\delta) = M(\delta, \rho, r)$ with $\int_{|x| < \rho} |V|\,|f|^2\,dx \le \delta \int_{|x| < r} |\nabla f|^2\,dx + M(\delta) \int_{|x| < r} |f|^2\,dx$ for every $f \in C_c^\infty(\mathbb{R}^d)$. Let $H$ be the Friedrichs extension of $-\Delta + V$ on $C_c^\infty(\mathbb{R}^d)$, a semibounded self-adjoint operator on $L^2(\mathbb{R}^d)$.

For each compact subset $K \subset \mathbb{R}^d$, define the exterior ground-state energy

$$
\Sigma(H; K) = \inf\!\left\{ \langle \psi, H\psi \rangle : \psi \in C_c^\infty(\mathbb{R}^d \setminus K),\; \|\psi\|_{L^2} = 1 \right\}.
$$

**Theorem (Persson 1960; Agmon 1982).** The bottom of the essential spectrum of $H$ satisfies

$$
\Sigma(H) := \inf \sigma_{\mathrm{ess}}(H) = \sup_{K \Subset \mathbb{R}^d} \Sigma(H; K) = \lim_{R \to \infty} \Sigma(H; \overline{B_R(0)}).
$$

In particular, if $\Sigma(H; \overline{B_R(0)}) \to +\infty$ as $R \to \infty$ (as for confining potentials $V(x) \to +\infty$), then $\sigma_{\mathrm{ess}}(H) = \emptyset$ and $H$ has purely discrete spectrum.

## Depends on

- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)
- [Representation of a densely defined closed nonnegative form](../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md)

## Proof depends on

- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)
- [Min–max principle for semibounded self-adjoint operators](unbounded-min-max-principle.md)

## Sources

- A. Persson, "Bounds for the discrete part of the spectrum of a semi-bounded Schrödinger operator", *Mathematica Scandinavica* 8 (1960), 143–153. https://doi.org/10.7146/math.scand.a-10602, conditions (A) and (B), p. 144, and Theorem 2.1 (localization formula for the bottom of the essential spectrum).
- S. Agmon, *Lectures on Exponential Decay of Solutions of Second-Order Elliptic Equations: Bounds on Eigenfunctions of N-Body Schrödinger Operators*, Mathematical Notes 29, Princeton University Press, 1982. https://doi.org/10.1515/9781400853076.
- P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory: With Applications to Schrödinger Operators*, Applied Mathematical Sciences 113, Springer, 1996. https://doi.org/10.1007/978-1-4612-0741-2, Chapter 14, §14.4, p. 145 (Persson's theorem: the bottom of the essential spectrum).
