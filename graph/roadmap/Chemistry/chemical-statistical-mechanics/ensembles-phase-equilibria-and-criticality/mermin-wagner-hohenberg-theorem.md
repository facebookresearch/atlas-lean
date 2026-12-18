# Mermin-Wagner-Hohenberg Theorem

Quantum Heisenberg ferromagnets and antiferromagnets with summable second-moment couplings in one or two dimensions have no spontaneous magnetization or staggered magnetization at any positive temperature: continuous spin symmetry cannot break there.

Let $d \in \{1, 2\}$, let $N \ge 2$ be even, and let $\Lambda_N = (\mathbb{Z}/N\mathbb{Z})^d$. Fix a spin quantum number $s \in \{\tfrac12, 1, \tfrac32, \dots\}$ and spin operators $\mathbf{S}_i = (S_i^x, S_i^y, S_i^z)$ on $\bigotimes_{i \in \Lambda_N} \mathbb{C}^{2s+1}$, with $[S_i^x, S_j^y] = \mathrm{i} \delta_{ij} S_i^z$ and cyclic permutations. Let $J : \mathbb{Z}^d \to \mathbb{R}$ satisfy $J(x) = J(-x)$, $J(0) = 0$ and

$$
\sum_{x \in \mathbb{Z}^d} |J(x)| \, |x|^2 < \infty ,
$$

and let $J_N(z) = \sum_{y \in z + N\mathbb{Z}^d} J(y)$ be its periodisation. Fix $Q \in \{0, \pi\}^d$, put $\epsilon_i = e^{\mathrm{i} Q \cdot i} \in \{\pm 1\}$, and for $h > 0$ let

$$
H_N(h) = - \sum_{i, j \in \Lambda_N} J_N(i - j) \, \mathbf{S}_i \cdot \mathbf{S}_j - h \sum_{i \in \Lambda_N} \epsilon_i S_i^z .
$$

For $\beta \in (0, \infty)$ let $\langle \cdot \rangle_{N, \beta, h}$ be the Gibbs state of $H_N(h)$ and $s_N(\beta, h) = N^{-d} \sum_{i \in \Lambda_N} \epsilon_i \langle S_i^z \rangle_{N, \beta, h}$. Then for every $\beta \in (0, \infty)$,

$$
\lim_{h \downarrow 0} \limsup_{N \to \infty} |s_N(\beta, h)| = 0 .
$$

The choice $Q = 0$ gives the ferromagnetic magnetization and $Q = (\pi, \dots, \pi)$ the Neel staggered magnetization.

## Context

The theorem shows that thermal spin waves destroy long-range order of continuous-symmetry systems in low dimensions, so magnetic ordering in layered materials and films needs anisotropy or long-range forces. Hohenberg's companion argument with the same Bogoliubov-inequality method rules out Bose-Einstein condensation and superfluid off-diagonal long-range order in one- and two-dimensional Bose fluids at positive temperature.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof applies the Bogoliubov inequality $\tfrac{\beta}{2} \langle \{A, A^\ast\} \rangle \, \langle [[C, H], C^\ast] \rangle \ge |\langle [C, A] \rangle|^2$, valid for any finite-dimensional Gibbs state, with $C = \sum_i e^{\mathrm{i} k \cdot i} S_i^{+}$ and $A = \sum_i e^{-\mathrm{i} (k + Q) \cdot i} S_i^{-}$. The commutator gives $|\langle [C, A] \rangle| = 2 N^d |s_N|$, the anticommutator summed over $k$ is bounded by $2 N^{2d} s(s+1)$, and the double commutator is bounded by $N^d (c_J k^2 + h |s_N|)$ up to constants, where the second-moment hypothesis on $J$ produces the factor $k^2$. Summing over the Brillouin zone yields an inequality of the form $s(s+1) \ge c \, \beta s_N^2 N^{-d} \sum_k (c_J k^2 + h |s_N|)^{-1}$, and the infrared divergence of $\int d^d k / k^2$ for $d \le 2$ forces $s_N \to 0$ as $h \downarrow 0$, with rates $O(h^{1/3})$ for $d = 1$ and $O(|\log h|^{-1/2})$ for $d = 2$. Prerequisites are the Bogoliubov inequality from the Duhamel inner product, spin commutator algebra on tensor products, and Riemann-sum comparison of the lattice Brillouin-zone sum with the infrared integral.

## Sources

- [N. D. Mermin and H. Wagner, Absence of ferromagnetism or antiferromagnetism in one- or two-dimensional isotropic Heisenberg models, Phys. Rev. Lett. 17 (1966) 1133-1136](https://doi.org/10.1103/PhysRevLett.17.1133)
- [P. C. Hohenberg, Existence of long-range order in one and two dimensions, Phys. Rev. 158 (1967) 383-386](https://doi.org/10.1103/PhysRev.158.383)
