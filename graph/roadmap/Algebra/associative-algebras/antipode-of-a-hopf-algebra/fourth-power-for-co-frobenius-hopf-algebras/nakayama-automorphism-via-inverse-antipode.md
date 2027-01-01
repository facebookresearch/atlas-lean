# The Nakayama automorphism in terms of the inverse antipode

Let $H$ be a Hopf algebra over a field $k$, with coproduct $\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and antipode $S$. Fix a nonzero left integral $\lambda\in H^*=\operatorname{Hom}_k(H,k)$, so $\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h\in H$. Write $\chi$ for its generalized Nakayama automorphism and $\alpha=\varepsilon\circ\chi$ for the distinguished character. Then for every $h\in H$,

$$
\chi(h)=\sum S^{-2}(h_1)\alpha(h_2).
$$

Here $S^{-2}$ is two applications of the inverse of the bijective antipode.

## Depends on

- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)
- [Generalized Nakayama automorphism for a left integral](generalized-nakayama-automorphism.md)
- [The distinguished character of a co-Frobenius Hopf algebra](distinguished-character.md)
- Bijectivity of the antipode for a co-Frobenius Hopf algebra (§1.1, p. 2).

## Proof depends on

- [A twisted translate that is a left integral](a-twisted-translate-that-is-a-left-integral.md): the functional $x\mapsto\sum\lambda(S^{-3}(h_1)x h_2)$ is a left integral.
- The space of left integrals in the dual is one-dimensional in the co-Frobenius case (§1.1, pp. 2–3), so this functional is a scalar multiple of $\lambda$.
- [Generalized Nakayama automorphism for a left integral](generalized-nakayama-automorphism.md): move the rightmost $h_2$ to the left as $\chi(h_2)$.
- [Injectivity of left multiplication inside an integral](injectivity-of-left-multiplication-inside-an-integral.md): recover the corresponding equality in $H$ from equality on all $x$.
- [The antipode preserves the counit](../unipotence-from-commuting-degree-one-elements/the-antipode-preserves-the-counit.md): identify the scalar by applying $\varepsilon$.
- [The distinguished character of a co-Frobenius Hopf algebra](distinguished-character.md): the scalar is $\alpha(h)$.
- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md): cancel the two adjacent inverse antipode powers using the coproduct.
- [The antipode reverses products](../unipotence-from-commuting-degree-one-elements/antipode-reverses-products.md): $S^{-2}$ preserves the order of the factors.
- [The antipode fixes the unit](../unipotence-from-commuting-degree-one-elements/antipode-fixes-unit.md): inverse powers fix the unit.
- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md): odd inverse powers reverse the coproduct in the integral calculation.

## Expansion

Compare the twisted translate and the scalar calculation with Lemma 2.5 and
check the bijectivity and one-dimensionality inputs in §1.1. The final
contraction uses $S^{-2}$ on the first coproduct factor, not $S^2$.

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, [*Radford’s $S^4$ formula for co-Frobenius Hopf algebras*](https://arxiv.org/pdf/math/0511535v2), arXiv:math/0511535v2 (2 June 2006), §1.1, pp. 2–3, and Lemma 2.5 with its proof, p. 5.
- The [arXiv listing](https://arxiv.org/abs/math/0511535) states that the paper was accepted for publication in the *Journal of Algebra* (v2 dated 2 June 2006; listing read 19 December 2026). Journal edition: [*Journal of Algebra* **307** (2007), no. 1, 330–342](https://doi.org/10.1016/j.jalgebra.2006.06.004), Zbl 1115.16016 (not read; unverified).
