# Finitary infinite oriented matroids

A finitary infinite oriented matroid on an arbitrary ground set $E$ is a family of finite-support signed circuits satisfying the finite signed-circuit axioms (C0)–(C3), generalizing finite oriented matroids to arbitrary families of real vectors with finite linear dependences.

Let $E$ be an arbitrary (possibly infinite) set. A family $\mathcal{C} \subseteq \{+, -, 0\}^E$ of signed sets is the signed-circuit family of a **finitary oriented matroid** $M = (E, \mathcal{C})$ if:

1. (**Finite support**) Every $X \in \mathcal{C}$ has finite support: $|\underline{X}| < \infty$.
2. (**Finite signed-circuit axioms**) $\mathcal{C}$ satisfies the [signed-circuit axioms](../oriented-matroid-axioms-and-duality/signed-circuit-axioms.md) (C0) $0 \notin \mathcal{C}$, (C1) symmetry $-\mathcal{C} = \mathcal{C}$, (C2) support incomparability, and (C3) weak signed-circuit elimination.

Because every $X \in \mathcal{C}$ has finite support, each finite restriction

$$
M|_F = (F, \{X|_F : X \in \mathcal{C},\; \underline{X} \subseteq F\})
$$

for finite $F \subseteq E$ is a finite oriented matroid (to which [weak–strong elimination equivalence](../oriented-matroid-axioms-and-duality/strong-and-weak-signed-circuit-elimination.md) applies on finite subsets), and the support family $\{\underline{X} : X \in \mathcal{C}\}$ defines a finitary underlying [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) $\underline{M}$ on $E$ (where a subset $I \subseteq E$ is independent precisely when every finite subset of $I$ is independent).

For example, every family of vectors $(v_e)_{e \in E}$ in a real vector space (of finite or infinite dimension) determines a finitary oriented matroid whose signed circuits are the sign vectors of support-minimal finite linear dependences $\sum_{e \in S} \lambda_e v_e = 0$. Dually, an infinite oriented matroid whose cocircuits all have finite support is called **cofinitary**; for instance, the dual of the finitary rank-1 uniform oriented matroid on $\mathbb{N}$ (realized by $v_n = +1 \in \mathbb{R}^1$) has finite cocircuits of size $2$ and a single opposite pair of infinite circuits supported on all of $\mathbb{N}$.

## Depends on

- [Signed-circuit axioms for finite oriented matroids](../oriented-matroid-axioms-and-duality/signed-circuit-axioms.md)
- [Equivalence of weak and strong signed-circuit elimination](../oriented-matroid-axioms-and-duality/strong-and-weak-signed-circuit-elimination.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Andreas W. M. Dress, "Duality theory for finite and infinite matroids with coefficients", *Advances in Mathematics* 59(2) (1986), 97–123, §§2–3, <https://doi.org/10.1016/0001-8708(86)90047-2>.
- William E. Fenton, "Completeness in oriented matroids", *Discrete Mathematics* 66(1–2) (1987), 79–89, <https://doi.org/10.1016/0012-365x(87)90120-8>.
- Henning Bruhn, Reinhard Diestel, Matthias Kriesell, Rudi Pendavingh, and Paul Wollan, "Axioms for infinite matroids", *Advances in Mathematics* 239 (2013), 18–46, <https://doi.org/10.1016/j.aim.2013.01.011>; read as arXiv:1003.3919v3, §§1 and 3, <https://arxiv.org/abs/1003.3919v3>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.2, <https://doi.org/10.1017/CBO9780511586507>.
