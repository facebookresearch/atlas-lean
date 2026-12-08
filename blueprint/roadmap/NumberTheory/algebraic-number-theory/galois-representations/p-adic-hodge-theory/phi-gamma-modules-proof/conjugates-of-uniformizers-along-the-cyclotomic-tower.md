# Galois conjugates of uniformizers along the cyclotomic tower

Let $k$ be a perfect field of characteristic $p$, $K_0 = W(k)[1/p]$, $\bar K$ an algebraic closure of $K_0$, $v$ the valuation of $\bar K$ with $v(p) = 1$, and $(\varepsilon^{(n)})_{n \ge 0}$ a compatible system of $p$-power roots of unity in $\bar K$, with $\varepsilon^{(0)} = 1$, $\varepsilon^{(1)} \ne 1$ and $(\varepsilon^{(n+1)})^p = \varepsilon^{(n)}$. Let $L \subset \bar K$ be a finite Galois extension of $K_0$, $K_{0,n} = K_0(\varepsilon^{(n)})$ and $L_n = K_{0,n}L$, so that $L_n/K_{0,n}$ is Galois with group $J_n = \operatorname{Gal}(L_n/K_{0,n})$; for $n$ large the restrictions $J_{n+1} \to J_n$ are isomorphisms, and $J$ is this common group. Assume that $L_n/K_{0,n}$ is totally ramified for every $n$, and let $\nu_n$ be a uniformizer of $L_n$. Then for every $g \in J$ with $g \ne 1$,

$$v(g(\nu_n) - \nu_n) \to 0 \quad (n \to \infty).$$

## Remarks

Fontaine–Ouyang, proof of Theorem 5.13, p. 122: "replacing $K_0$ by a finite unramified extension, we may assume $L_n/K_{0,n}$ is totally ramified for any $n$." Their proof of Lemma 5.14, p. 123: "This follows immediately from (1.53) and the proof of Proposition 1.95."

## Depends on

None among the pages.

## Proof depends on

- [The different through the ramification groups](../../../../../RingTheory/ramification/decomposition-and-inertia-groups/different-ramification-properties-of-sep.md), for (1.53)
- [Tate's trace theorem for a totally ramified Z_p-extension](../period-rings/sen-theory/ramification-estimates-for-z-p-extensions/tate-s-trace-theorem-for-a-totally-ramified-z-p-extension.md), for the proof of Proposition 1.95

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <https://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 122: "Let $K_{0,n} = K_0(\varepsilon^{(n)})$ and $L_n = K_{0,n}L$, then $L_n/K_{0,n}$ is Galois with Galois group $J_n = \operatorname{Gal}(L_n/K_{0,n})$ and for $n$ large, we have $J_n = J_{n+1} = \cdots := J$. Since $\bar k \subset \mathcal{O}_{\overline{E}_0}$, replacing $K_0$ by a finite unramified extension, we may assume $L_n/K_{0,n}$ is totally ramified for any $n$. Let $\nu_n$ be a generator of the maximal ideal of $\mathcal{O}_{L_n}$, then $\mathcal{O}_{L_n} = \mathcal{O}_{K_{0,n}}[\nu_n]$ since $L_n/K_{0,n}$ is totally ramified."
  - Lemma 5.14, p. 122: "For any $g \in J$, $g \neq 1$, we have $v(g(\nu_n) - \nu_n) \to 0$ as $n \to +\infty$." Its proof, p. 123: "This follows immediately from (1.53) and the proof of Proposition 1.95."
  - §1.3.5, Proposition 1.82, (1.53), pp. 31–32, for "a finite Galois extension of local fields with Galois group $G$": "$v_L(\mathfrak{D}_{L/K}) = \sum_{s \neq 1} i_G(s) = \sum_{i=0}^{\infty}(|G_i| - 1) = \int_{-1}^{\infty}(|G_u| - 1)\,du = |G_0| \int_{-1}^{\infty}(1 - |G^v|^{-1})\,dv$".
  - §1.4.2, Proposition 1.95, p. 37: "If $L$ be a finite extension of $K_\infty$, then $\operatorname{Tr}_{L/K_\infty}(\mathcal{O}_L) \supset \mathfrak{m}_{K_\infty}$." Its proof: "Put $L_n = L_0K_n$. Then by (1.55), $v_K(\mathfrak{D}_{L_n/K_n}) = \int_{-1}^{\infty}\left(|\operatorname{Gal}(K_n/K)^v|^{-1} - |\operatorname{Gal}(L_n/K)^v|^{-1}\right)dv$. Suppose that $\operatorname{Gal}(L_0/K)^v = 1$ for $v \geq h$, then $\operatorname{Gal}(L/K)^v \subseteq \Gamma$ and $\operatorname{Gal}(L_n/K)^v = \operatorname{Gal}(K_n/K)^v$ for $v \geq h$. We have $v_K(\mathfrak{D}_{L_n/K_n}) \leq \int_{-1}^{h} |\operatorname{Gal}(K_n/K)^v|^{-1}\,dv \to 0$ as $n \to \infty$ by (1.68)."
