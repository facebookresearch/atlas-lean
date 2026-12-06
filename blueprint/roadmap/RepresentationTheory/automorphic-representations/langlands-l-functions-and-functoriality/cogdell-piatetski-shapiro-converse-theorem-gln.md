# Cogdell–Piatetski-Shapiro converse theorem for GLₙ

An irreducible admissible representation $\pi = \bigotimes'_v \pi_v$ of $\mathrm{GL}_n(\mathbb{A}_K)$ whose twisted Rankin–Selberg $L$-functions $L(s, \pi \times \tau)$ are nice for all cuspidal $\tau$ on $\mathrm{GL}_m(\mathbb{A}_K)$ ($1 \le m \le n - 1$) is cuspidal automorphic.

Let $K$ be a number field and let $n \ge 2$ be an integer. Let $\pi = \bigotimes'_v \pi_v$ be an irreducible admissible representation of $\mathrm{GL}_n(\mathbb{A}_K)$ such that its central character $\omega_\pi$ is an idele class character (trivial on $K^\times$), and $L(s, \pi) = \prod_v L(s, \pi_v)$ converges absolutely in some right half-plane. For an integer $m \ge 1$ and an irreducible cuspidal automorphic representation $\tau$ of $\mathrm{GL}_m(\mathbb{A}_K)$, say that the completed Rankin–Selberg $L$-function $L(s, \pi \times \tau)$ is **nice** if it extends to an entire function on $\mathbb{C}$, is bounded in vertical strips of finite width, and satisfies the functional equation relating $L(s, \pi \times \tau)$ and $L(1 - s, \tilde{\pi} \times \tilde{\tau})$.

**Theorem (Cogdell–Piatetski-Shapiro converse theorem for $\mathrm{GL}_n$).**

1. **Full-twist form ($1 \le m \le n - 1$; Cogdell–Piatetski-Shapiro 1994, Theorem 1).** If $L(s, \pi \times \tau)$ is nice for every cuspidal automorphic representation $\tau$ of $\mathrm{GL}_m(\mathbb{A}_K)$ with $1 \le m \le n - 1$, then $\pi$ is a cuspidal automorphic representation of $\mathrm{GL}_n(\mathbb{A}_K)$.

## Expansion

The sharp form below is stated in Cogdell–Piatetski-Shapiro (1999) but is not settled by a source checked at review, so it is kept out of the statement:

1. **Sharp $(n - 2)$-twist form.** Assume moreover that $n \ge 3$ and that every local component $\pi_v$ is generic. Fix any finite set $S$ of finite places of $K$ (possibly empty) and a fixed idele class character $\eta$ of $K$. Suppose that $L(s, \pi \times \tau)$ is nice for every cuspidal automorphic representation $\tau$ of $\mathrm{GL}_m(\mathbb{A}_K)$ ($1 \le m \le n - 2$) that is unramified at all places in $S$ (twisted by $\eta$ if $S \ne \varnothing$). Then there exists an automorphic representation $\Pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$ (a **quasi-automorphic** lift) such that $\Pi_v \cong \pi_v$ for all $v \notin S$ (and if $S = \varnothing$, $\pi$ itself is a cuspidal automorphic representation).

Note on the sharp bound $n - 2$: reducing the required twist rank from $n - 1$ to $n - 2$ is what makes functorial lifts such as Kim–Shahidi's $\mathrm{GL}_2 \times \mathrm{GL}_3 \to \mathrm{GL}_6$ ($n - 2 = 4$) and Kim's exterior square $\bigwedge^2 \colon \mathrm{GL}_4 \to \mathrm{GL}_6$ (from which $\mathrm{Sym}^4 \colon \mathrm{GL}_2 \to \mathrm{GL}_5$ is extracted via decomposing $\bigwedge^2(\mathrm{Sym}^3\pi)$ as $(\mathrm{Sym}^4\pi \otimes \omega_\pi) \boxplus \omega_\pi^3$) accessible from Langlands–Shahidi $L$-functions.

Break into: (1) construction of the mirabolic Fourier–Whittaker candidate $\varphi_W(g)$ invariant under the mirabolic subgroup $P_n(K)$ and the dual candidate $\tilde{\varphi}_W$; (2) identification of the global Rankin–Selberg integral against cusp forms $\tau$ on $\mathrm{GL}_m$ ($1 \le m \le n - 2$) via spectral decomposition on $\mathrm{GL}_{n-1}$; (3) proof of the identity $\varphi_W(g) = \tilde{\varphi}_W(g)$ on the double-coset support via Mellin inversion and the $(n-2)$ functional equations; (4) generation of $\mathrm{GL}_n(K)$ by $P_n(K)$ and the long Weyl element $w_n$ to conclude left $\mathrm{GL}_n(K)$-invariance; and (5) passing from $S \ne \varnothing$ (congruence-level invariance) to an automorphic representation $\Pi$ agreeing outside $S$.

## Depends on

- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for the $n = 2$ base case of the converse theorem
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for Rankin–Selberg $L$-functions $L(s, \pi \times \tau)$
- [Nice L-data](../../../NumberTheory/zeta-l-functions/axiomatic-l-functions/is-nice.md), for the axiomatic niceness conditions (entire, bounded in vertical strips, functional equation)
- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](../automorphic-representations-of-gl-n/whittaker-fourier-expansion.md), for global Whittaker Fourier expansions on $\mathrm{GL}_n(\mathbb{A}_K)$

## Proof depends on

- [Fourier expansion and global Whittaker models of cusp forms on GLₙ](../automorphic-representations-of-gl-n/whittaker-fourier-expansion.md), for building the mirabolic Fourier expansion $\varphi_W$ from local Whittaker models
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for relating Rankin–Selberg integrals to $L(s, \pi \times \tau)$
- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for the inductive Mellin-inversion strategy

## Sources

- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for GLₙ", Publ. Math. IHÉS 79 (1994), 157–214 ([Numdam](https://www.numdam.org/item/PMIHES_1994__79__157_0/)).
- J. W. Cogdell and I. I. Piatetski-Shapiro, "Converse theorems for GLₙ, II", J. Reine Angew. Math. 507 (1999), 165–188, Theorem 1 and Theorem 2 ([DOI](https://doi.org/10.1515/crll.1999.507.165)).
- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GLₙ", Fields Institute Monographs 20, AMS, 2004, Lecture 10 (Converse theorems for $\mathrm{GL}_n$) ([AMS](https://bookstore.ams.org/fim-20)).
