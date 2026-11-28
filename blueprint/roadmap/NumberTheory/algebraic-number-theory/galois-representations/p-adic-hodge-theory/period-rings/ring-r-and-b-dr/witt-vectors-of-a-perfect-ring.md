# Teichmüller expansion of Witt vectors over a perfect ring

Let $A$ be a perfect ring of characteristic $p$, that is, $x \mapsto x^p$ is a bijection of $A$; let $W(A)$ be the ring of $p$-typical Witt vectors of $A$ and $[x] = (x, 0, 0, \dots) \in W(A)$ the Teichmüller representative of $x \in A$. Every $a = (a_0, a_1, a_2, \dots) \in W(A)$ satisfies

$$a = \sum_{n \ge 0} p^n \bigl[a_n^{p^{-n}}\bigr],$$

the series converging for the $p$-adic topology of $W(A)$. Consequently every element of $W(A)$ can be written as $\sum_{n \ge 0} p^n [x_n]$ for a unique sequence $(x_n)_{n \ge 0}$ of elements of $A$, namely $x_n = a_n^{p^{-n}}$. Moreover, the projection $(a_0, a_1, \dots) \mapsto (a_0, \dots, a_{n-1})$ induces an isomorphism $W(A)/p^n W(A) \cong W_n(A)$ for every $n \ge 1$ (in particular $W(A)/pW(A) \cong A$), and $W(A)$ is separated and complete for the $p$-adic topology.

Mathlib provides the Witt vectors and the ingredients of the proof: `WittVector`, `WittVector.teichmuller` with `WittVector.teichmuller_coeff_zero` and `WittVector.teichmuller_coeff_pos`, the Verschiebung `WittVector.verschiebung` with `WittVector.iterate_verschiebung_coeff` and `WittVector.eq_iterate_verschiebung`, the Frobenius `WittVector.frobenius` with `WittVector.verschiebung_frobenius` ($V\varphi = p$ in characteristic $p$) and `WittVector.coeff_frobenius_charP`, and, for a perfect ring, `WittVector.frobeniusEquiv`.

## Proof depends on

- The coordinate expansion $(a_0, a_1, \dots) = \sum_{n \ge 0} V^n([a_n])$ in $W(B)$ for any commutative ring $B$, with $V$ the Verschiebung, and the multiplicativity of $x \mapsto [x]$ (Fontaine–Ouyang, Definition 1.35, Proposition 1.36 (2), (1.30)–(1.31)).
- In characteristic $p$, $V\varphi = \varphi V = p$ on $W(A)$ for the Witt vector Frobenius $\varphi(a_0, a_1, \dots) = (a_0^p, a_1^p, \dots)$ (Lemma 1.37), from $p \cdot (a_0, a_1, \dots) = (0, a_0^p, a_1^p, \dots)$, which follows from the congruence $M(p)_n \equiv X_{n-1}^p \bmod p$ for the Witt polynomials of multiplication by $p$ (Lemma 1.28 (4)). As $A$ is perfect, $\varphi$ is bijective on $W(A)$, so $V^n([a_n]) = p^n \varphi^{-n}([a_n]) = p^n [a_n^{p^{-n}}]$.
- The exact sequences $0 \to W_k(A) \xrightarrow{V^r} W_{k+r}(A) \to W_r(A) \to 0$ (Proposition 1.36 (1), (1.29)), which together with $V^n W(A) = p^n W(A)$ give $W(A)/p^n W(A) \cong W_n(A)$, and hence $p$-adic separatedness and completeness, $W(A)$ being the inverse limit of the $W_n(A)$.
- Uniqueness: $\sum_n p^n [x_n]$ has coordinates $(x_n^{p^n})_n$ by the first two bullets, and $x \mapsto x^{p^n}$ is injective on the perfect ring $A$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §1.2.2, Lemma 1.28 (p. 11), Definition 1.35 and Proposition 1.36 (p. 14), Lemma 1.37 and Proposition 1.38 with (1.32) (p. 15).
