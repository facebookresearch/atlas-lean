# Hecke operators $T_p$, $p \nmid N$, are self-adjoint for the Petersson product on $S_2(\Gamma_0(N))$

Let $N \ge 1$, let $p$ be a prime with $p \nmid N$, and let $S_2(\Gamma_0(N))$ be the space of
[cusp forms](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $2$ for [$\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md). Let
$\langle f, g \rangle$ be the [Petersson pairing](../petersson-inner-product/petersson.md) on
$S_2(\Gamma_0(N))$,

$$\langle f, g \rangle = \int_{\Gamma_0(N) \backslash \mathbb{H}} \overline{f(\tau)} \, g(\tau) \, (\operatorname{Im} \tau)^2 \, d\mu(\tau),$$

with $d\mu = dx \, dy / y^2$, and let $T_p$ be the [Hecke operator](../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md)

$$T_p f = \sum_{j=0}^{p-1} f \mid_2 \begin{pmatrix} 1 & j \\ 0 & p \end{pmatrix} + f \mid_2 \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix},$$

the double coset operator of $\Gamma_0(N) \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \Gamma_0(N)$. Then for all
$f, g \in S_2(\Gamma_0(N))$,

$$\langle T_p f, g \rangle = \langle f, T_p g \rangle.$$

The proof is Milne's level-one argument (Lemma 5.22, Theorem 5.23), adapted to $\Gamma_0(N)$. For
$\alpha \in \mathrm{GL}_2(\mathbb{R})^+$ the pointwise identity
$\overline{(f \mid_2 \alpha)} \, g \, y^2 = \bigl(\overline{f} \, (g \mid_2 \alpha') \, y^2\bigr) \circ \alpha$, with
$\alpha' = \det(\alpha) \, \alpha^{-1}$, moves the slash across the pairing once the integral is taken
over a fundamental set of a congruence subgroup small enough that both integrands are invariant. Both
sides are normalized by the index. The adjugates of the representatives above are
$\begin{pmatrix} 1 & -j \\ 0 & 1 \end{pmatrix} \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}$ and
$\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$. A relation
$\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix} \gamma' = \gamma \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$ with
$\gamma, \gamma' \in \Gamma_0(N)$, from $mp - nN = 1$, identifies the two remaining integrals.

## Depends on

- [Cusp form](../modular-curves-and-hecke-operators-of-level-n/cusp-form.md), for $S_2(\Gamma_0(N))$
- [Congruence subgroup $\Gamma_0(N)$](../modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), for the group
- [Petersson pairing of cusp forms for Γ₀(N)](../petersson-inner-product/petersson.md), for $\langle f, g \rangle$
- [Hecke operators $T_n$ on weight-two cusp forms for a group of level $N$](../modular-curves-and-hecke-operators-of-level-n/hecke-operators-of-level-n-steps/hecke-operators-of-level-n.md), for $T_p$

## Proof depends on

- [Additivity of the Petersson pairing](../petersson-inner-product/petersson-add-left.md), for the sum over the representatives

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31,
  <https://www.jmilne.org/math/CourseNotes/MF.pdf>: Lemma 5.22, p. 76, $\langle f \mid_k \alpha, g \mid_k \alpha \rangle = \langle f, g \rangle$
  for $\alpha \in \mathrm{GL}_2(\mathbb{R})^+$, computed on a smaller congruence subgroup and normalized by the
  quotient of the volumes of the fundamental domains; Theorem 5.23 and Lemma 5.24, p. 77,
  $\langle T(n) f, g \rangle = \langle f, T(n) g \rangle$ at level one, with $\alpha' = p \, \alpha^{-1}$. Read.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §5.5, Theorem 5.5.3. As cited, not read.
