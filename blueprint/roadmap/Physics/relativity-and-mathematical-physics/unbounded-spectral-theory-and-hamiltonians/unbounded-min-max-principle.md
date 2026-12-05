# Min–max principle for semibounded self-adjoint operators

For a semibounded self-adjoint operator $A$, the $n$-th variational Rayleigh–Ritz value $\mu_n(A)$ equals either the $n$-th discrete eigenvalue below the bottom of the essential spectrum or the threshold $\inf \sigma_{\mathrm{ess}}(A)$ itself.

Let $A : D(A) \to \mathcal{H}$ be a self-adjoint operator bounded from below on an infinite-dimensional complex Hilbert space $\mathcal{H}$ ($\langle \psi, A\psi \rangle \ge c_0\|\psi\|^2$ on $D(A)$ for some $c_0 \in \mathbb{R}$, inner product conjugate-linear in the first variable). Fix any $c < c_0$ so that $A - c I > 0$, and let $Q(A) = D((A - c I)^{1/2})$ be its quadratic-form domain (independent of the choice of $c < c_0$) with closed quadratic form $q_A(\psi) = \langle \psi, A\psi \rangle$ (extended to $Q(A)$). Set $\Sigma = \inf \sigma_{\mathrm{ess}}(A) \in (-\infty, +\infty]$ (with $\inf \emptyset = +\infty$).

For each integer $n \ge 1$, define the $n$-th **min–max value** by

$$
\mu_n(A) = \sup_{\varphi_1, \dots, \varphi_{n-1} \in \mathcal{H}} \; \inf_{\substack{\psi \in D(A),\; \|\psi\| = 1 \\ \psi \perp \varphi_1, \dots, \varphi_{n-1}}} \langle \psi, A\psi \rangle,
$$

with the same value obtained when the infimum is taken over any core of $A$ or any form core inside $Q(A)$ (replacing $\langle \psi, A\psi \rangle$ by $q_A(\psi)$).

**Theorem (Rayleigh–Ritz / Courant–Fischer min–max principle).** For every integer $n \ge 1$, the sequence $\mu_1(A) \le \mu_2(A) \le \dots$ satisfies exactly one of the following:

1. $\mu_n(A) < \Sigma$, in which case $A$ has at least $n$ eigenvalues strictly below $\Sigma$ (counted with multiplicity) and $\mu_n(A)$ equals the $n$-th smallest eigenvalue of $A$; or
2. $\mu_n(A) = \Sigma$, in which case $A$ has at most $n - 1$ eigenvalues strictly below $\Sigma$ and $\mu_k(A) = \Sigma$ for all $k \ge n$.

Equivalently,

$$
\mu_n(A) = \inf_{\substack{V \subseteq Q(A) \\ \dim V = n}} \; \sup_{\substack{\psi \in V \\ \|\psi\| = 1}} q_A(\psi).
$$

In particular, if $A \le B$ in the form sense ($Q(B) \subseteq Q(A)$ and $q_A(\psi) \le q_B(\psi)$ on $Q(B)$), then $\mu_n(A) \le \mu_n(B)$ for all $n \ge 1$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Representation of a densely defined closed nonnegative form](../../../Analysis/operator-theory/spectral-theory/closed-nonnegative-form-representation.md)
- [Weyl's essential spectrum theorem for unbounded self-adjoint operators](weyl-essential-spectrum-invariance-unbounded.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Courant–Fischer min–max, lower-bound form](../../../Analysis/operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/exists-unit-ge-of-submodule.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (ISBN 978-0-12-585004-9)., Chapter XIII, §XIII.1, Theorems XIII.1 and XIII.2 (min–max principle for semibounded self-adjoint operators).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 4, §4.2, Theorem 4.14 (min–max theorem in operator and quadratic-form formulations).
