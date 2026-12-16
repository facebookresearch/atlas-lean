# Real charts from conjugation-symmetric Taylor coefficients

When the stable eigenvalues include complex-conjugate pairs, the complex parameterization of a stable manifold is real on a real $d$-dimensional slice of its polydisc, provided its Taylor coefficients have the matching conjugation symmetry; for a real vector field the coefficients determined by the invariance equation always have it.

Let $n \ge 1$ and $d \ge 1$, and let $s \ge 0$ with $2s \le d$. Let $\sigma_s$ be the $d \times d$ permutation matrix that swaps coordinates $2i - 1$ and $2i$ for $i = 1, \dots, s$ and fixes coordinates $2s + 1, \dots, d$. Define involutions:

- on $d$-tuples $v$ of complex numbers or of vectors in $\mathbb{C}^n$: $v^* = \sigma_s \bar v$, that is, $(v^*)_{2i-1} = \overline{v_{2i}}$ and $(v^*)_{2i} = \overline{v_{2i-1}}$ for $i \le s$, and $(v^*)_j = \overline{v_j}$ for $j > 2s$;
- on multi-indices $k \in \mathbb{N}^d$: $k^* = \sigma_s k$ (no conjugation);
- on families $a = (a_k)_{k \in \mathbb{N}^d}$ with $a_k \in \mathbb{C}^n$: $(a^*)_k = \overline{a_{k^*}}$.

Let $\nu \in (0, \infty)^d$ with $\nu^* = \nu$, let $B_\nu = \{\theta \in \mathbb{C}^d : |\theta_i| \le \nu_i\}$, and let

$$B_\nu^{\mathrm{sym}} = \{\theta \in B_\nu : \theta^* = \theta\} = \{\theta \in B_\nu : \theta_{2i} = \overline{\theta_{2i-1}} \text{ for } i \le s, \ \theta_j \in \mathbb{R} \text{ for } j > 2s\},$$

a set of real dimension $d$ (equal to $\{\theta \in \mathbb{R}^d : |\theta_i| \le \nu_i\}$ when $s = 0$).

1. Let $a = (a_k)_{k \in \mathbb{N}^d}$ satisfy $\sum_k |a^j_k|\, \nu_1^{k_1} \cdots \nu_d^{k_d} < \infty$ for each component $j = 1, \dots, n$, and put $P(\theta) = \sum_k a_k \theta^k$ on $B_\nu$. If $a^* = a$, that is $a_{k^*} = \overline{a_k}$ for every $k$, then $P(\theta) \in \mathbb{R}^n$ for every $\theta \in B_\nu^{\mathrm{sym}}$.
2. Let $p \in \mathbb{R}^n$, let $g$ be holomorphic on a neighbourhood of $p$ in $\mathbb{C}^n$ and real, $g(\bar u) = \overline{g(u)}$, with $g(p) = 0$. Let $\lambda_1, \dots, \lambda_d$ be all the eigenvalues of $Dg(p)$ with negative real part, non-resonant as in [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md), with $s$ conjugate pairs ordered so that $\lambda^* = \lambda$, and let the eigenvectors $\xi = (\xi_1, \dots, \xi_d)$, $Dg(p)\xi_i = \lambda_i \xi_i$, be chosen with $\xi^* = \xi$. Then the coefficients $a$ of the unique formal solution with $a_0 = p$ and $a_{e_i} = \xi_i$ satisfy $a^* = a$. Hence, whenever this series satisfies the summability condition of part 1, its sum $P$ is real on $B_\nu^{\mathrm{sym}}$.

## Depends on

- [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md): the formal solution in part 2.

## Proof depends on

- [Non-resonant homological equations at an equilibrium](non-resonant-homological-equations-at-an-equilibrium.md): uniqueness of the formal solution, applied to $a$ and to $a^*$, which solves the same coefficient equations with the same first-order data.

## Sources

- J. B. van den Berg, J. D. Mireles James and C. Reinhardt, *Computing (un)stable manifolds with validated error bounds: non-resonant and resonant spectra*, J. Nonlinear Sci. 26(4) (2016), 1055–1095, §2.1, the matrices (10), the involutions (11)–(12), the set (13), the symmetry (14) and Lemma 2.1 with its proof (part 1), and §4, Lemma 4.1 (the coefficient map commutes with the involution) and Lemma 4.2, whose proof obtains the symmetry of a solution from its uniqueness (part 2); section, lemma and equation numbers as in the authors' manuscript dated 2 June 2015.
- R. Castelli, J.-P. Lessard and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (I): Efficient numerics via the Floquet normal form*, SIAM J. Appl. Dyn. Syst. 14(1) (2015), 132–167, Remark 2.15 (numbering as in the authors' manuscript dated 27 May 2014), which applies the same conjugate-variable device to the Fourier–Taylor coefficients of manifolds of periodic orbits.
