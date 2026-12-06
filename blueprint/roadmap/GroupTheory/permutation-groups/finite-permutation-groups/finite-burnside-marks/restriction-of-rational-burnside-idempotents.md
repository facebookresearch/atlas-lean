# Restriction of rational Burnside idempotents

For finite groups $F,G$, let $\alpha:F\to G$ be a homomorphism and
$\alpha^*:A(G)_{\mathbb Q}\to A(F)_{\mathbb Q}$ the rational extension
of restriction of finite actions along $\alpha$. For $H\leq G$,

$$
\alpha^*e_H^G=\sum_{[K],\ K\leq F:\ [\alpha(K)]=[H]} e_K^F,
$$

with the sum over $F$-conjugacy classes and the displayed condition in
the set of $G$-conjugacy classes. The sum may be empty and need not be
a single idempotent. No injectivity or surjectivity of $\alpha$ is needed.

## Proof sketch

On a finite $G$-set $X$, the restricted action is $f\cdot x=\alpha(f)\cdot x$.
Thus $(\alpha^*X)^K=X^{\alpha(K)}$ as sets, also when $\alpha$ has a kernel
or a proper image. Counting extends this identity to virtual $G$-sets and
then by rational linearity. Hence
the image of the coordinate indicator for $H$ is the indicator of its
full inverse image under the map of conjugacy-class sets. Translating
back by the rational mark isomorphism gives the formula. For inclusion
of a subgroup $F\leq G$, the terms are the distinct $F$-classes of subgroups
of $F$ conjugate to $H$ in $G$, rather than a single $G$-class counted twice.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Rational primitive idempotents of a Burnside ring](rational-burnside-primitive-idempotents.md)

## Sources

- Stefan Schwede, *Lectures on Equivariant Stable Homotopy Theory*, 19 October 2026 — [checked edition](https://www.math.uni-bonn.de/~schwede/equivariant.pdf), §6, construction of the restriction of finite actions (epimorphism and subgroup inclusion), p. 67; fixed-point counts, p. 68.
- Serge Bouc, *Burnside rings*, in *Handbook of Algebra*, vol. 2 (2000) — [author copy](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf), §3.3, the indicator description of the rational idempotents and the subgroup fixed-point calculation in the proof of Lemma 3.3.1(2), author p. 8. The identity for an arbitrary homomorphism follows by the same fixed-point test above.
