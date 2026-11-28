# Ramification of totally ramified Z_p-extensions

This node is still to be broken down. It covers the ramification estimates for a totally ramified $\mathbb{Z}_p$-extension on which [Tate's normalized traces](tate-normalized-traces.md) and Sen's almost étale descent are built. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang, a complete discretely valued field of characteristic $0$ whose residue field is perfect of characteristic $p$, $v_K$ the valuation of $\bar K$ with $v_K(K^\times) = \mathbb{Z}$, $e = v_K(p)$, and $K_\infty/K$, $\Gamma$, $\Gamma_n$, $K_n$ as on that page. The statements are as follows.

- **Different through the upper numbering.** For a finite Galois extension $L/K$ of local fields with group $G$, $v_K(\mathfrak{D}_{L/K}) = \int_{-1}^{\infty} (1 - |G^v|^{-1})\,dv$ (1.54), and for finite Galois extensions $L \supseteq M \supseteq K$, $v_K(\mathfrak{D}_{L/M}) = \int_{-1}^{\infty} \bigl(|\operatorname{Gal}(M/K)^v|^{-1} - |\operatorname{Gal}(L/K)^v|^{-1}\bigr)\,dv$ (1.55).
- **Trace of powers of the maximal ideal** (Corollary 1.79). For a finite extension $L/K$ of $p$-adic fields with ramification index $e_{L/K}$ and $\mathfrak{D}_{L/K} = \mathfrak{m}_L^m$, one has $\operatorname{Tr}_{L/K}(\mathfrak{m}_L^n) = \mathfrak{m}_K^r$ for every integer $n$, where $r = \lfloor (m+n)/e_{L/K} \rfloor$.
- **Upper numbering of the tower** (1.68). Define $v_0 < v_1 < \dots$ by $\Gamma^v = \Gamma_n$ for $v_n < v \le v_{n+1}$ (and $\Gamma^v = \Gamma$ for $v \le v_0$). Then $v_{n+1} = v_n + e$ for $n \gg 0$, and $\operatorname{Gal}(K_n/K)^v = \Gamma^v\Gamma_n/\Gamma_n$ is $\Gamma_i/\Gamma_n$ for $v_i < v \le v_{i+1}$, $i \le n$, and $1$ otherwise.
- **Almost étale condition.** For every finite extension $L$ of $K_\infty$, $\operatorname{Tr}_{L/K_\infty}(\mathcal{O}_L) \supseteq \mathfrak{m}_{K_\infty}$ (Proposition 1.95). Hence for every $a > 0$ there is $x \in L$ with $v_K(x) > -a$ and $\operatorname{Tr}_{L/K_\infty}(x) = 1$ (Corollary 1.96, the almost étale condition (1.69)). Both remain true with $K_\infty$ replaced by any field $M$ with $K_\infty \subset M \subset L$ (Remark 1.97).
- **Different of the layers** (Proposition 1.98). There is a constant $c$ with $v_K(\mathfrak{D}_{K_n/K}) = en + c + p^{-n}a_n$, where $(a_n)$ is bounded.
- **Trace estimate** (Corollary 1.99). There is a constant $c$, independent of $n$, with $v_K(p^{-n}\operatorname{Tr}_{K_n/K}(x)) \ge v_K(x) - c$ for all $x \in K_n$ (1.71). Its proof gives $v_K(\mathfrak{D}_{K_{n+1}/K_n}) = e + p^{-n}b_n$ with $(b_n)$ bounded, and $v_K(p^{-1}\operatorname{Tr}_{K_{n+1}/K_n}(x)) \ge v_K(x) - ap^{-n}$ for a constant $a$.

## Depends on

- [Ramification groups of local fields](../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for the lower numbering $G_i$
- [Upper numbering of ramification groups](../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for the upper numbering $G^v$ of finite and infinite Galois extensions, in (1.54), (1.55) and (1.68)

## Proof depends on

- [Ramification groups of local fields](../../../../discriminants-ramification/ramification-groups-of-local-fields.md), for the function $i_G$ and the formula $v_L(\mathfrak{D}_{L/K}) = \sum_{s \ne 1} i_G(s) = \sum_{i \ge 0}(|G_i| - 1)$ of (1.53)
- [Upper numbering of ramification groups](../../../../discriminants-ramification/upper-numbering-of-ramification-groups.md), for Herbrand's theorem (Fontaine–Ouyang, Theorem 1.71), which gives (1.68) and the change of variables in (1.53)–(1.54), and for the compatibility of the upper numbering of an infinite Galois extension with quotients
- the different and its trace characterization (Proposition 1.77, Corollary 1.78, Proposition 1.80 with Euler's Lemma 1.81), and Sen's filtration theorem with its consequence $v_{n+1} = v_n + e$ (Proposition 1.91, or Wyman's result for $\mathbb{Z}_p$), all listed under Expansion

## Expansion

A good expansion states and links:

1. the different $\mathfrak{D}_{L/K}$ and the equivalence $\operatorname{Tr}(\mathfrak{b}) \subseteq \mathfrak{a} \iff \mathfrak{b} \subseteq \mathfrak{a}\mathfrak{D}_{L/K}^{-1}$ (Fontaine–Ouyang, Proposition 1.77), its transitivity (Corollary 1.78), the trace formula of Corollary 1.79, and $\mathfrak{D}_{L/K} = (f'(x))$ for a generator $x$ of $\mathcal{O}_L$ with minimal polynomial $f$ (Proposition 1.80, Lemma 1.81);
2. the formulas (1.53)–(1.54) (Proposition 1.82) and (1.55) (Corollary 1.83);
3. Sen's filtration theorem for a totally ramified Galois extension whose group $G$ is a $p$-adic Lie group with Lie filtration $(G(n))$: there is a constant $c$ with $G^{ne+c} \subseteq G(n) \subseteq G^{ne-c}$ for all $n$ (Theorem 1.92, (1.66)), with Proposition 1.90 ($G^v \cap G(n) = G(n)^{\Psi_n(v)}$) and Proposition 1.91 ($v_{n+1} = v_n + e$ and $v_n = ne + c$ for $n \ge n_1$), and its specialization (1.68) to $G = \mathbb{Z}_p$ (proved earlier by Wyman, "Wildly ramified gamma extensions", Amer. J. Math. 91 (1969), as cited by Fontaine–Ouyang, Remark 1.93);
4. Proposition 1.95, Corollary 1.96 and Remark 1.97 (the almost étale condition);
5. Proposition 1.98 and Corollary 1.99 (the trace estimate (1.71)).

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  Proposition 1.77, p. 30; Corollaries 1.78–1.79 and Proposition 1.80 with Lemma 1.81, p. 31; Proposition 1.82 ((1.53), (1.54)) and Corollary 1.83 ((1.55)), p. 32; Theorem 1.71 (Herbrand), p. 27; §1.4.1: Propositions 1.90–1.91 and Theorem 1.92, p. 35, Remark 1.93, p. 36; §1.4.2: (1.68) and Proposition 1.95 with its proof (by (1.55), (1.68) and Corollary 1.79), p. 37; Corollary 1.96, Remark 1.97 ("(1.69) is called the almost étale condition."), Proposition 1.98 and Corollary 1.99 with its proof, p. 38.
- O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version, 2009),
  <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 13.1.2 (Tate), p. 199 (for an infinitely ramified Galois extension $K_\infty/K$ whose group is isomorphic to $\mathbb{Z}_p$ near the identity, the trace $\operatorname{Tr}_{M/K_\infty}(\mathcal{O}_M)$ contains $\mathfrak{m}_{K_\infty}$ for every finite $M/K_\infty$), and Example 13.1.1, pp. 198–199 (such a $K_\infty$ is a totally ramified $\mathbb{Z}_p$-extension of a finite layer).
