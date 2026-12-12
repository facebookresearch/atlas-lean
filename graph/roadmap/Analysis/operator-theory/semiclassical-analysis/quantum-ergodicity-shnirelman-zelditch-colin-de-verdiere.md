# Quantum ergodicity theorem (Shnirelman–Zelditch–Colin de Verdière)

On a compact smooth Riemannian manifold $(M, g)$ whose geodesic flow on $S^*M$ is ergodic with respect to normalized Liouville measure $\mu_L$, almost all Laplace eigenfunctions equidistribute microlocally in phase space: there is a density-one subsequence whose semiclassical defect measure is $\mu_L$.

**Theorem (Shnirelman–Zelditch–Colin de Verdière).** Let $(M, g)$ be a compact connected smooth $n$-dimensional Riemannian manifold without boundary ($n \ge 2$) such that the geodesic flow $\varphi_t$ on $S^*M$ is ergodic with respect to the normalized Liouville probability measure $\mu_L$. Let $(\varphi_j)_{j \ge 0}$ be any orthonormal basis of $L^2(M)$ consisting of eigenfunctions $-\Delta_g \varphi_j = \lambda_j \varphi_j$ with $0 = \lambda_0 < \lambda_1 \le \lambda_2 \le \cdots$.

Then there exists a subset $J \subseteq \mathbb{N}$ of asymptotic density $1$,

$$
\lim_{N \to \infty} \frac{\#(J \cap \{0, 1, \dots, N\})}{N + 1} = 1,
$$

such that for every classical pseudodifferential operator $A \in \Psi^0_{\mathrm{cl}}(M)$ with principal symbol $a = \sigma_0(A)|_{S^*M}$,

$$
\lim_{\substack{j \to \infty \\ j \in J}} \langle A \varphi_j, \varphi_j \rangle_{L^2(M)} = \int_{S^*M} a\,d\mu_L.
$$

In particular, choosing $A$ to be multiplication by $f \in C^\infty(M)$ gives weak-* convergence of $|\varphi_j|^2\,d\mathrm{vol}_g$ to the normalized volume measure $\operatorname{Vol}_g(M)^{-1}\,d\mathrm{vol}_g$ along $j \in J$. The proof combines the quantum variance bound with von Neumann's mean ergodic theorem ($\|\langle a \rangle_T - \bar{a}\|_{L^2(\mu_L)} \to 0$ as $T \to \infty$) and a diagonal extraction over a countable dense family of observables.

## Depends on

- [Local Weyl law and semiclassical quantum variance bound](quantum-variance-and-local-weyl-law.md)
- [Existence of semiclassical defect measures](semiclassical-defect-measures-existence.md)
- [Support and Hamiltonian flow invariance of semiclassical defect measures](support-and-hamiltonian-invariance-of-defect-measures.md)

## Proof depends on

- [Local Weyl law and semiclassical quantum variance bound](quantum-variance-and-local-weyl-law.md)
- [Existence of semiclassical defect measures](semiclassical-defect-measures-existence.md)
- [Support and Hamiltonian flow invariance of semiclassical defect measures](support-and-hamiltonian-invariance-of-defect-measures.md)

## Sources

- Alexander I. Shnirelman, "Ergodic properties of eigenfunctions", *Uspekhi Mat. Nauk* **29** (1974), no. 6, 181–182.
- Yves Colin de Verdière, "Ergodicité et fonctions propres du laplacien", *Communications in Mathematical Physics* **102** (1985), 497–502, Théorème 1, [DOI: 10.1007/bf01209296](https://doi.org/10.1007/bf01209296).
- Steven Zelditch, "Uniform distribution of eigenfunctions on compact hyperbolic surfaces", *Duke Mathematical Journal* **55** (1987), 919–941, Theorem 1, [DOI: 10.1215/s0012-7094-87-05546-3](https://doi.org/10.1215/s0012-7094-87-05546-3).
- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Theorem 15.5, [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
