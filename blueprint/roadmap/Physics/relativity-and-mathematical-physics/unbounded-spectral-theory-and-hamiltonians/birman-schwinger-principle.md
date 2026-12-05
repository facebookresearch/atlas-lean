# Birman–Schwinger principle for negative eigenvalues

For a Schrödinger operator $-\Delta - W$ with nonnegative relatively form-compact potential $W \ge 0$, the number of eigenvalues below $-E < 0$ equals the number of eigenvalues greater than $1$ of the compact operator $W^{1/2}(-\Delta + E)^{-1}W^{1/2}$.

Let $d \ge 1$ and let $W : \mathbb{R}^d \to [0, \infty)$ be a measurable nonnegative function such that the quadratic form $\psi \mapsto \int_{\mathbb{R}^d} W|\psi|^2\,dx$ is relatively form-compact with respect to $-\Delta$ on $H^1(\mathbb{R}^d)$ (for instance, $W \in L^{d/2}(\mathbb{R}^d)$ when $d \ge 3$, or $W \in L^p(\mathbb{R}^d) + (L^\infty)_0(\mathbb{R}^d)$ with $p > \max(d/2, 1)$). Let $H = -\Delta - W$ be the unique semibounded self-adjoint operator associated to the closed form $\int (|\nabla\psi|^2 - W|\psi|^2)\,dx$ on $H^1(\mathbb{R}^d)$, which has $\sigma_{\mathrm{ess}}(H) = [0, \infty)$.

For each $E > 0$, define the **Birman–Schwinger operator** on $L^2(\mathbb{R}^d)$ by

$$
K_E = W^{1/2} (-\Delta + E)^{-1} W^{1/2}.
$$

**Theorem (Birman 1961; Schwinger 1961).** For every $E > 0$, $K_E$ extends to a bounded, nonnegative, compact self-adjoint operator on $L^2(\mathbb{R}^d)$, and the number of eigenvalues of $H = -\Delta - W$ strictly below $-E$ (counted with multiplicity) equals the number of eigenvalues of $K_E$ strictly greater than $1$ (counted with multiplicity):

$$
N(-E;\, -\Delta - W) = \operatorname{rank} E_{K_E}((1, \infty)).
$$

Moreover, $E \mapsto K_E$ is norm-continuous and strictly decreasing on $(0, \infty)$, and letting $E \downarrow 0$ yields the total negative-eigenvalue count $N(0; H)$ as $\lim_{E \downarrow 0} \operatorname{rank} E_{K_E}((1, \infty))$.

## Depends on

- [Representation of a densely defined closed nonnegative form](../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md)
- [Min–max principle for semibounded self-adjoint operators](unbounded-min-max-principle.md)

## Proof depends on

- [Min–max principle for semibounded self-adjoint operators](unbounded-min-max-principle.md)
- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)

## Sources

- R. L. Frank, A. Laptev and T. Weidl, *Schrödinger Operators: Eigenvalues and Lieb–Thirring Inequalities*, Cambridge Studies in Advanced Mathematics 200, Cambridge University Press, 2022. https://doi.org/10.1017/9781009218436, Chapter 3, §3.3, Proposition 3.17 (Birman–Schwinger principle for Schrödinger operators).
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (ISBN 978-0-12-585004-9)., Chapter XIII, §XIII.3, pp. 98–100 (Birman–Schwinger kernel and bound-state counting).
