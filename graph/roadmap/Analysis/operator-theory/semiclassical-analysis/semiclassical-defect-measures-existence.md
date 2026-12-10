# Existence of semiclassical defect measures

Every $L^2$-bounded family $(u(h))_{0 < h \le h_0}$ on $\mathbb{R}^n$ or a compact smooth manifold $M$ admits a subsequence $h_j \to 0^+$ along which the semiclassical quadratic forms $\langle \operatorname{Op}_{h_j}^w(a) u(h_j), u(h_j) \rangle_{L^2}$ converge to integration against a finite nonnegative Radon measure $\mu$ on phase space.

**Theorem (Lions–Paul / Gérard–Leichtnam / Zworski).** Let $X = \mathbb{R}^n$ or a compact smooth $n$-dimensional manifold without boundary ($n \ge 1$), and let $(u(h))_{0 < h \le h_0}$ satisfy $\sup_{0 < h \le h_0} \|u(h)\|_{L^2(X)} \le C < \infty$. Then there exist a sequence $h_j \to 0^+$ and a finite nonnegative Radon measure $\mu$ on $T^*X$ with $\mu(T^*X) \le C^2$ such that

$$
\lim_{j \to \infty} \langle \operatorname{Op}_{h_j}^w(a) u(h_j), u(h_j) \rangle_{L^2(X)} = \int_{T^*X} a(x, \xi)\,d\mu(x, \xi) \qquad \text{for all } a \in C_c^\infty(T^*X).
$$

Such a limit $\mu$ is a *semiclassical defect measure* (or *microlocal defect measure*) of $(u(h))$. Positivity of $\mu$ follows from the semiclassical sharp Gårding inequality. If $X = M$ is compact, $\|u(h_j)\|_{L^2(M)} = 1$, and $(u(h_j))$ is $h_j$-oscillating (no $L^2$ mass escapes to $|\xi| = \infty$, e.g. $\|(1 - \chi(h_j D)) u(h_j)\|_{L^2} \to 0$ as the cutoff radius tends to $\infty$), then $\mu$ is a probability measure: $\mu(T^*M) = 1$.

## Depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)

## Proof depends on

- [Semiclassical Weyl quantization and $h$-pseudodifferential operators](semiclassical-weyl-quantization.md)
- [Semiclassical Calderón–Vaillancourt and sharp Gårding inequalities](semiclassical-calderon-vaillancourt-and-garding.md)

## Sources

- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorem 5.2, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
- Pierre-Louis Lions and Thierry Paul, "Sur les mesures de Wigner", *Revista Matemática Iberoamericana* **9** (1993), 553–618, [DOI: 10.4171/RMI/143](https://doi.org/10.4171/RMI/143).
- Patrick Gérard and Éric Leichtnam, "Ergodic properties of eigenfunctions for the Dirichlet problem", *Duke Mathematical Journal* **71** (1993), 559–607, [DOI: 10.1215/S0012-7094-93-07122-0](https://doi.org/10.1215/S0012-7094-93-07122-0).
