# Weyl's essential spectrum theorem for unbounded self-adjoint operators

Two unbounded self-adjoint operators whose resolvents differ by a compact operator have the same essential spectrum; in particular, relatively $(-\Delta)$-compact potentials preserve $\sigma_{\mathrm{ess}}(-\Delta + V) = [0, \infty)$.

Let $A$ be a (possibly unbounded) self-adjoint operator on a complex Hilbert space $\mathcal{H}$ with projection-valued spectral measure $E_A$. The **discrete spectrum** $\sigma_{\mathrm{disc}}(A)$ consists of isolated points $\lambda \in \sigma(A)$ whose eigenspace $\ker(A - \lambda I)$ is finite-dimensional, and the **essential spectrum** is its complement $\sigma(A) \setminus \sigma_{\mathrm{disc}}(A)$, denoted $\sigma_{\mathrm{ess}}(A)$. By Weyl's criterion, $\lambda \in \sigma_{\mathrm{ess}}(A)$ if and only if there is a sequence $\psi_n \in D(A)$ with $\|\psi_n\| = 1$, $\psi_n \rightharpoonup 0$ weakly, and $\|(A - \lambda I)\psi_n\| \to 0$.

**Theorem (Weyl's essential spectrum theorem).** Let $A$ and $B$ be self-adjoint operators on $\mathcal{H}$. If there exists $z \in \rho(A) \cap \rho(B)$ such that the resolvent difference

$$
(B - z I)^{-1} - (A - z I)^{-1}
$$

is a compact operator on $\mathcal{H}$, then $\sigma_{\mathrm{ess}}(B) = \sigma_{\mathrm{ess}}(A)$.

**Corollary (Relatively compact perturbations and Schrödinger operators).**

1. If $B = A + V$ where $V$ is symmetric and **relatively $A$-compact** (meaning $D(A) \subseteq D(V)$ and $V(A - i I)^{-1}$ is compact), then $V$ is infinitesimally $A$-bounded, $A + V$ is self-adjoint on $D(A)$, and $\sigma_{\mathrm{ess}}(A + V) = \sigma_{\mathrm{ess}}(A)$.
2. On $L^2(\mathbb{R}^d)$ ($d \ge 1$), if $V = V_1 + V_2$ is real-valued with $V_1 \in L^p(\mathbb{R}^d)$ for some $p \ge 2$ satisfying $p > d/2$, and $V_2 \in L^\infty(\mathbb{R}^d)$ satisfying $\lim_{|x|\to\infty} V_2(x) = 0$, then $V$ is relatively $(-\Delta)$-compact, so $H = -\Delta + V$ satisfies $\sigma_{\mathrm{ess}}(H) = [0, \infty)$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Kato–Rellich perturbation theorem](kato-rellich-perturbation-theorem.md)

## Proof depends on

- [Singular sequences and the essential spectrum of a self-adjoint operator](../../../Analysis/operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/singular-sequences.md)
- [Essential Spectrum add compact](../../../Analysis/not-yet-classified/essential-spectrum/essential-spectrum-add-compact.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*, Academic Press, 1978 (ISBN 978-0-12-585004-9)., Chapter XIII, §XIII.4, Theorem XIII.14 and Corollaries 1–2 (Weyl's theorem for unbounded resolvent-compact perturbations).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 6, §6.2, Theorem 6.19 (invariance of the essential spectrum under relatively compact perturbations).
