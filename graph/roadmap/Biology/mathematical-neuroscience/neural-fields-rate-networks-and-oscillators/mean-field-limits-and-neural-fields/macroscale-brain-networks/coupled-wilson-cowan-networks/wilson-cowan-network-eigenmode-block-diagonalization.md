# Eigenmode block-diagonalization of a diffusively coupled Wilson–Cowan network

Linearizing a homogeneous Wilson–Cowan connectome network with symmetric diffusive excitatory coupling around a spatially uniform equilibrium decouples the $2N \times 2N$ Jacobian into $N$ independent $2 \times 2$ blocks indexed by the connectome Laplacian eigenvalues.

**Theorem.** Consider $N \ge 2$ identical refractory-free Wilson–Cowan nodes with uniform external drives $(P, Q)$ coupled diffusively through a real symmetric positive semidefinite connectome Laplacian $L$ (with $L\mathbf{1} = 0$, orthonormal eigenbasis $\{v_m\}_{m=1}^N$, and eigenvalues $0 = \mu_1 \le \mu_2 \le \dots \le \mu_N$) and coupling $\kappa \ge 0$:

$$
\tau_E \dot{E}_k = -E_k + S_E\bigl(c_{EE} E_k - c_{EI} I_k - \kappa (L E)_k + P\bigr), \qquad \tau_I \dot{I}_k = -I_k + S_I(c_{IE} E_k - c_{II} I_k + Q).
$$

Let $(E^*, I^*)$ be an equilibrium of the single-node system; then $(E^*\mathbf{1}, I^*\mathbf{1})$ is a spatially uniform equilibrium of the full network, and its $2N \times 2N$ Jacobian is orthogonally similar to the block-diagonal direct sum $\bigoplus_{m=1}^N J_m$, where each $2 \times 2$ eigenmode block is

$$
J_m = J_0 - \begin{pmatrix} \kappa\,\mu_m\, s_E / \tau_E & 0 \\ 0 & 0 \end{pmatrix} \qquad (m = 1, \dots, N),
$$

with $J_0$ the isolated-node Jacobian and $s_E = S_E'(c_{EE} E^* - c_{EI} I^* + P)$.

**Derivation.** Because $L\mathbf{1} = 0$, the coupling term vanishes at $E = E^*\mathbf{1}$. In Kronecker-product form, the $2N \times 2N$ linearization around the uniform equilibrium is $\mathcal{J} = I_N \otimes J_0 - L \otimes B$, where $B = \begin{pmatrix} \kappa s_E / \tau_E & 0 \\ 0 & 0 \end{pmatrix}$. Conjugating by the orthogonal matrix $V \otimes I_2$ (whose columns are $v_m$) diagonalizes $L$ into $\operatorname{diag}(\mu_1, \dots, \mu_N)$, yielding $\bigoplus_{m=1}^N (J_0 - \mu_m B) = \bigoplus_{m=1}^N J_m$.

## Depends on

- [Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node](single-node-wilson-cowan-hopf-bifurcation-criterion.md)
- [Weighted Laplacian of a multigraph](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Pos Semidef Laplacian](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Proof depends on

- [Purely imaginary eigenvalue (Hopf onset) criterion for a Wilson–Cowan node](single-node-wilson-cowan-hopf-bifurcation-criterion.md)
- [Weighted Laplacian of a multigraph](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Pos Semidef Laplacian](../../../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Sources

- L. M. Pecora and T. L. Carroll, "Master stability functions for synchronized coupled systems," *Physical Review Letters* 80(10) (1998), 2109–2112. <https://doi.org/10.1103/PhysRevLett.80.2109>
- H. Nakao, "Complex Ginzburg–Landau equation on networks and its non-uniform dynamics," *European Physical Journal Special Topics* 223(12) (2014), 2411–2421. <https://doi.org/10.1140/epjst/e2014-02220-1>
- G. Deco, V. Jirsa, A. R. McIntosh, O. Sporns, and R. Kötter, "Key role of coupling, delay, and noise in resting brain fluctuations," *Proceedings of the National Academy of Sciences* 106(25) (2009), 10302–10307. <https://doi.org/10.1073/pnas.0901831106>
