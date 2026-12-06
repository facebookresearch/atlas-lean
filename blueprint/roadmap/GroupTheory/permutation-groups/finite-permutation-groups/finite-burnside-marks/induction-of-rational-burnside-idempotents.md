# Induction of rational Burnside idempotents

For finite $G$ and subgroups $L\leq H\leq G$, rational additive induction
acts on the primitive idempotent $e_L^H$ by

$$
\operatorname{ind}_H^G e_L^H=[N_G(L):N_H(L)]\,e_L^G.
$$

This is an identity of rational virtual sets. The scalar records the
normalizer index: additive induction does not in general preserve
idempotents.

## Proof sketch

The fixed-coset induction formula shows that the $K$-mark is zero unless
$K$ is $G$-conjugate to $L$. At $K=L$, the nonzero summands are those cosets
$gH$ such that $g^{-1}Lg$ is $H$-conjugate to $L$. These are exactly the
cosets in $N_G(L)H/H$: multiplying $g$ on the right by a suitable element
of $H$ puts it in $N_G(L)$. Each contributes $1$. Their number is
$[N_G(L):N_G(L)\cap H]=[N_G(L):N_H(L)]$, so the mark is the stated multiple
of the indicator. Equivalently the formula follows by applying transitivity
to the induction of $e_L^L$, with Bouc's index normalization for $L\leq H$
and $L\leq G$.

## Depends on

- [Additive induction on Burnside marks](induction-on-burnside-marks.md)
- [Rational primitive idempotents of a Burnside ring](rational-burnside-primitive-idempotents.md)

## Sources

- Serge Bouc, *Burnside rings*, in *Handbook of Algebra*, vol. 2 (2000) — [author copy](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf), Lemma 3.3.1(3) and (3.3.3), author pp. 8–9; the balanced induction construction in §2.2, author p. 2.
