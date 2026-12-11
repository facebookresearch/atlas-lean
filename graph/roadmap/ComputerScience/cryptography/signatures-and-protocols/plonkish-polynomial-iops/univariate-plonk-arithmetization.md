# Univariate PLONK arithmetization over a multiplicative subgroup

Univariate PLONK arithmetizes a fan-in-2 arithmetic circuit over a multiplicative subgroup $H = \langle \omega \rangle$ as a low-degree gate-selector polynomial identity modulo $Z_H(X) = X^n - 1$ together with a wire copy-constraint permutation.

Let $\mathbb{F}$ be a finite field containing a multiplicative subgroup $H = \langle \omega \rangle \subset \mathbb{F}^\times$ of order $n \ge 1$, with vanishing polynomial $Z_H(X) = X^n - 1$. A *univariate PLONK constraint system* of size $n$ consists of:

- Five selector polynomials $q_L, q_R, q_O, q_M, q_C \in \mathbb{F}_{<n}[X]$ encoding the linear, multiplicative, and constant gate coefficients at each gate index $\omega^i \in H$ ($0 \le i < n$);
- A copy-constraint permutation $\sigma$ of the $3n$ wire positions $H \times \{1, 2, 3\}$, encoded by three interpolation polynomials $S_{\sigma_1}, S_{\sigma_2}, S_{\sigma_3} \in \mathbb{F}_{<n}[X]$ using three distinct coset shifts $k_1, k_2, k_3 \in \mathbb{F}^\times$ so that $k_1 H, k_2 H, k_3 H$ are pairwise disjoint.

Given a public-input polynomial $\mathrm{PI} \in \mathbb{F}_{<n}[X]$, three wire polynomials $a, b, c \in \mathbb{F}_{<n}[X]$ satisfy the system if:

1. (*Gate constraints*) The gate polynomial is divisible by $Z_H(X)$:

$$
q_L(X) a(X) + q_R(X) b(X) + q_O(X) c(X) + q_M(X) a(X) b(X) + q_C(X) + \mathrm{PI}(X) \equiv 0 \pmod{Z_H(X)}.
$$

2. (*Copy constraints*) Writing $w_1 = a, w_2 = b, w_3 = c$, for every $h \in H$ and $j \in \{1, 2, 3\}$, if $\sigma(h, j) = (h', j')$ then $w_j(h) = w_{j'}(h')$.

## Depends on

- [Polynomial interactive oracle proofs](polynomial-iop.md)
- [HyperPlonk: Plonk over the Boolean hypercube with linear-time prover](hyperplonk.md)

## Proof depends on

- [Polynomial interactive oracle proofs](polynomial-iop.md)
- [HyperPlonk: Plonk over the Boolean hypercube with linear-time prover](hyperplonk.md)

## Sources

- B. Chen, B. Bünz, D. Boneh, and Z. Zhang, "HyperPlonk: Plonk with Linear-Time Prover and High-Degree Custom Gates", *EUROCRYPT 2023*, LNCS 14005, Section 2 ([DOI 10.1007/978-3-031-30617-4_17](https://doi.org/10.1007/978-3-031-30617-4_17)).
- A. Chiesa, Y. Hu, M. Maller, P. Mishra, N. Vesely, and N. Ward, "Marlin: Preprocessing zkSNARKs with Universal and Updatable SRS", *EUROCRYPT 2020*, LNCS 12105 ([DOI 10.1007/978-3-030-45721-1_26](https://doi.org/10.1007/978-3-030-45721-1_26)).
- A. Gabizon, Z. J. Williamson, and O. Ciobotaru, "PLONK: Permutations over Lagrange-bases for Oecumenical Noninteractive arguments of Knowledge", *IACR Cryptology ePrint Archive* 2019/953, Sections 6–7 ([eprint.iacr.org/2019/953](https://eprint.iacr.org/2019/953)).
