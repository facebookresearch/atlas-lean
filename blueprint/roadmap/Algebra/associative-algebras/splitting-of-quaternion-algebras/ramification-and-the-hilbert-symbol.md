# Ramification of $H_{a,b}$ at a prime is detected by the Hilbert symbol

Let $a, b \in \mathbb{Q}^\times$ and let $p$ be a prime. Then $p$ ramifies in the quaternion algebra
$H_{a,b}$ if and only if the $p$-adic Hilbert symbol $(a, b)_p$ of the images of $a$ and $b$ in
$\mathbb{Q}_p$ equals $-1$, that is, if and only if $a x^2 + b y^2 = 1$ has no solution
$x, y \in \mathbb{Q}_p$.

Write $N(x_0, x_1, x_2, x_3) = x_0^2 - a x_1^2 - b x_2^2 + ab x_3^2$ for the norm form of
$H_{a,b} \otimes \mathbb{Q}_p$. By the local criterion for ternary forms with
$(a_1, a_2, a_3) = (1, -a, -b)$, for which $(-a_1 a_2, -a_1 a_3)_p = (a, b)_p$, the ternary form
$z^2 - a x^2 - b y^2$ is isotropic over $\mathbb{Q}_p$ if and only if $(a, b)_p = 1$, and by the
reduction to a ternary form, $N$ is isotropic over $\mathbb{Q}_p$ if and only if
$z^2 - a x^2 - b y^2$ is. So it suffices to show that $H_{a,b} \otimes \mathbb{Q}_p$ splits if and
only if $N$ is isotropic over $\mathbb{Q}_p$.

- If $N$ is isotropic, the algebra splits, by the splitting criterion for an isotropic norm form.
- Conversely, suppose $H_{a,b} \otimes \mathbb{Q}_p \cong M_2(\mathbb{Q}_p)$. For
  $\alpha = x_0 + x_1 i + x_2 j + x_3 ij$ put $\bar\alpha = x_0 - x_1 i - x_2 j - x_3 ij$; from
  $i^2 = a$, $j^2 = b$, $ij = -ji$ and $(ij)^2 = -ab$ one computes
  $\alpha\bar\alpha = \bar\alpha\alpha = N(x_0, x_1, x_2, x_3)$. The matrix algebra $M_2(\mathbb{Q}_p)$
  has a nonzero element that is not invertible, such as the matrix unit $E_{11}$, so
  $H_{a,b} \otimes \mathbb{Q}_p$ has a nonzero element $\alpha$ that is not invertible. If
  $N(\alpha) \neq 0$, then $\bar\alpha / N(\alpha)$ would be an inverse of $\alpha$; hence
  $N(\alpha) = 0$ with $(x_0, x_1, x_2, x_3) \neq 0$, and $N$ is isotropic.

This equivalence of splitting with a nontrivial zero of the norm form is Milne's Exercise IV.5.7(b),
for a quaternion algebra over any field of characteristic not two, with the hint
$\alpha\bar\alpha = N$ used above.

## Depends on

- [The ramified primes of the quaternion algebra $H_{a,b}$](quaternion-algebra-ramified-primes.md)
- [The $p$-adic Hilbert symbol](../../../NumberTheory/p-adic-numbers/hilbert-symbol/padic-hilbert-symbol.md)

## Proof depends on

- [A diagonal ternary form has a nonzero zero exactly when $(-a_1 a_2, -a_1 a_3) = 1$](../../../NumberTheory/quadratic-forms-sums-of-squares/ternary-local-criteria/ternary-isotropy-via-norms.md), with $(a_1, a_2, a_3) = (1, -a, -b)$, for the isotropy of $z^2 - a x^2 - b y^2$ exactly when $(a, b)_p = 1$
- [Anisotropy of the quaternion norm form reduces to a ternary form](forall-quaternary-norm-form-eq-zero-iff.md), to pass between the norm form and $z^2 - a x^2 - b y^2$
- [Quaternion algebras with isotropic norm form split](nonempty-alg-equiv-matrix-of-norm-form-e.md), for the splitting when the norm form is isotropic

## Sources

- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  <https://doi.org/10.1007/978-3-030-56694-4>: Main Theorem 5.4.4, p. 74 (for $B = (a, b \mid F)$
  with $\operatorname{char} F \neq 2$: $B \simeq M_2(F)$ if and only if the norm form is isotropic,
  if and only if $\langle a, b \rangle$ represents $1$); Definition 12.4.1 and the paragraph after it,
  p. 193 (the Hilbert symbol $(a, b)_F$ over a local field is $1$ exactly when the quaternion algebra
  splits, exactly when $a x^2 + b y^2 = 1$ has a solution); §14.1, p. 218 (a place is ramified in $B$
  when the completion is a division ring).
- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: Exercise IV.5.7(b), p. 144 (a quaternion algebra
  $H(a, b)$ over a field of characteristic $\neq 2$ is isomorphic to $M_2$ if and only if its norm form
  has a nontrivial zero, with the hint $\alpha\bar\alpha = N(\alpha)$).
