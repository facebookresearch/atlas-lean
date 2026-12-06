# Birman–Kuroda theorem and the invariance principle

If the resolvents of two self-adjoint operators differ by a trace-class operator, then the wave operators exist, are complete, and remain invariant under admissible strictly increasing functions $\varphi(H), \varphi(H_0)$.

Let $H_0$ and $H$ be self-adjoint operators on a separable complex Hilbert space $\mathcal{H}$. A real function $\varphi$ on an open set $I \subseteq \mathbb{R}$ is **admissible** if $I$ is a finite union of disjoint open intervals covering $\sigma(H_0) \cup \sigma(H)$ up to a Lebesgue-null set, and on each component interval $\varphi$ is continuously differentiable with $\varphi'(\lambda) > 0$ and $\varphi'$ locally of bounded variation (in the sense of Reed–Simon §XI.3 and Kato Ch. X §4.7).

**Theorem (Birman 1962; Kuroda 1963; invariance principle).** Suppose there exists $z \in \rho(H) \cap \rho(H_0)$ such that the resolvent difference is trace class:

$$
(H - z I)^{-1} - (H_0 - z I)^{-1} \in \mathcal{I}_1(\mathcal{H}).
$$

Then:

1. **Existence and completeness (Kuroda–Birman):** The Møller wave operators $W_\pm(H, H_0)$ exist and are complete, with $\operatorname{ran} W_\pm(H, H_0) = \mathcal{H}_{\mathrm{ac}}(H)$.
2. **Invariance principle:** For every admissible function $\varphi$ as above, the wave operators $W_\pm(\varphi(H), \varphi(H_0))$ exist, are complete, and coincide with $W_\pm(H, H_0)$:

$$
W_\pm(\varphi(H), \varphi(H_0)) = W_\pm(H, H_0).
$$

More generally, the same conclusions hold if $(H - z I)^{-m} - (H_0 - z I)^{-m} \in \mathcal{I}_1(\mathcal{H})$ for some integer $m \ge 1$, or under Birman's local trace-class criterion ($E_H(J)(H - H_0)E_{H_0}(J)$ extends to a trace-class operator for every bounded interval $J \subset \mathbb{R}$ with $E_{H_0}(J)\mathcal{H} \subseteq D(H)$). For Schrödinger operators $H = -\Delta + V$ on $L^2(\mathbb{R}^3)$, the resolvent difference is trace class whenever $V \in L^1(\mathbb{R}^3) \cap L^2(\mathbb{R}^3)$, proving completeness there.

## Depends on

- [Møller wave operators and the intertwining property](moller-wave-operators-and-intertwining.md)
- [Asymptotic completeness and unitarity of the scattering operator](asymptotic-completeness-and-scattering-matrix.md)

## Proof depends on

- [Kato–Rosenblum trace-class scattering theorem](kato-rosenblum-theorem.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics III: Scattering Theory*, Academic Press, 1979 (ISBN 978-0-12-585003-2), Chapter XI, §XI.3, Theorems XI.9, XI.10, and XI.11 (Kuroda–Birman theorem and Birman's invariance principle).
- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Classics in Mathematics, Springer, 1995. https://doi.org/10.1007/978-3-642-66282-9, Chapter X, §4.6, Theorem 4.12 (resolvent trace-class criterion and invariance principle).
- D. R. Yafaev, *Mathematical Scattering Theory: General Theory*, Translations of Mathematical Monographs 105, AMS, 1992. https://doi.org/10.1090/mmono/105, Chapter 6, §§6.2–6.5 (Birman–Kuroda theorem and invariance principle).
