# Theta embedding of level r

Let $K$, $A$, $g$, $L$, $r$, $A_n(K)$, $j$, a good choice $(i_x)_{x \in A_{r^2}(K)}$, a set $\Gamma$
of representatives in $A_{r^2}(K)$ of $A_{r^2}(K) / A_r(K)$ and the isomorphism $\varphi \colon
\Gamma(A, L)^{\Gamma} \to \Gamma(A, L^{\otimes r^2})$ be as for the
[bases for the sections of $L^{\otimes r^2}$](bases-for-sections-of-l-tensor-r-squared.md). A
bijection $\Gamma \cong \{1, \dots, r^{2g}\}$ gives, through $\varphi$, an isomorphism $\Gamma(A,
L)^{\oplus r^{2g}} \to \Gamma(A, L^{\otimes r^2})$ and therefore an isomorphism

$$\mathbb{P}(\Gamma(A, L^{\otimes r^2})) \cong \mathbb{P}_K^{r^{2g} - 1}.$$

The line bundle $L^{\otimes r^2}$ is very ample on $A$, so it defines an embedding $A \to
\mathbb{P}(\Gamma(A, L^{\otimes r^2}))$. Its composite with the isomorphism above is the **theta
embedding** of level $r$, an embedding of $K$-varieties

$$\Theta \colon A \to \mathbb{P}_K^{r^{2g} - 1}.$$

## Expansion

This node is still to be broken down. A good expansion states and links Lefschetz's theorem that
$M^{\otimes n}$ is very ample for every ample line bundle $M$ on an abelian variety and every
integer $n \ge 3$, which this page uses with $n = r^2$ and which Pazuki uses without a reference,
"(since $r^2 \ge 4 > 3$)" (§2.3.3, p. 9); Milne's course notes state the case $n = 3$ without proof:
"It is known (but difficult to prove) that if D is ample on A, then 3D is always very ample"
(Chapter I, §6, p. 30).

## Depends on

- [Bases for the sections of $L^{\otimes r^2}$ from a good choice](bases-for-sections-of-l-tensor-r-squared.md),
  for the isomorphism $\varphi$
- [Maps from the sections of L to the sections of $L^{\otimes r^2}$ defined by a good choice](maps-defined-by-a-good-choice.md),
  for $\Gamma$ and $\varphi$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.2, pp. 8–9 (the bijection $\Gamma
  \cong \{1, \dots, r^{2g}\}$ and the isomorphism (2)), and §2.3.3, p. 9 (the very ampleness of
  $L^{\otimes r^2}$ and the theta embedding (3)). The published version was not read, and the
  numbering of §2.3 (Lemma 2.4, Proposition 2.5) was not compared with it.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §6, p. 30.
