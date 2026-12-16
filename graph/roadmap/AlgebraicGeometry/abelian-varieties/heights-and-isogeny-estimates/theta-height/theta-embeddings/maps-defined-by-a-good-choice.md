# Maps from the sections of L to the sections of $L^{\otimes r^2}$ defined by a good choice

Let $K$, $A$, $g$, $L$, $r$, $A_n(K)$, $t_x$ and $[n]$ be as for a
[good choice of isomorphisms](good-choice-of-isomorphisms.md), let $j \colon [r]^* L \to
L^{\otimes r^2}$ be the isomorphism compatible with the rigidification of $L$, as for the
[isomorphisms under multiplication by r](multiplication-by-r-and-r-torsion-translations.md), and
let $(i_x)_{x \in A_{r^2}(K)}$ be a good choice, and write $\Gamma(A, M)$ for the $K$-vector space
of global sections of a line bundle $M$ on $A$. For $x \in A_{r^2}(K)$, let

$$\varphi_x \colon \Gamma(A, L) \to \Gamma(A, L^{\otimes r^2}), \qquad s \mapsto (i_x \circ t_x^*
\circ j \circ [r]^*) s.$$

For a set $\Gamma$ of representatives in $A_{r^2}(K)$ of $A_{r^2}(K) / A_r(K)$, let

$$\varphi \colon \Gamma(A, L)^{\Gamma} \to \Gamma(A, L^{\otimes r^2}), \qquad (s_x)_{x \in \Gamma}
\mapsto \sum_{x \in \Gamma} \varphi_x(s_x).$$

## Depends on

- [Isomorphisms of a symmetric line bundle under multiplication by r and translation by r-torsion points](multiplication-by-r-and-r-torsion-translations.md)
- [Good choice of isomorphisms](good-choice-of-isomorphisms.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.2, p. 8 (the maps $\varphi_x$, and
  $\Gamma$ and $\varphi$ in Proposition 2.5). The published version was not read, and the numbering
  of §2.3 (Lemma 2.4, Proposition 2.5) was not compared with it.
