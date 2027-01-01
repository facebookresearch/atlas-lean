# The fourth iterate of the antipode of a co-Frobenius Hopf algebra

Let $H$ be a Hopf algebra over a field $k$, with antipode $S$, coproduct $\Delta$ and counit $\varepsilon$. Write $H^*=\operatorname{Hom}_k(H,k)$ and $\Delta(h)=\sum h_1\otimes h_2$. Assume $H$ is **co-Frobenius**: there is a nonzero $\lambda\in H^*$ satisfying $\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h$. Thus $\lambda$ is a left integral in the dual, not an element of $H$. No bound on $\dim_k H$ is assumed.

Use the following conventions for the two distinguished elements:

- The grouplike $g\in H$ satisfies $\Delta(g)=g\otimes g$, $\varepsilon(g)=1$, and is specified by $\sum\lambda(h_1)h_2=\lambda(h)g^{-1}$. It is **the inverse** of $g$ that occurs on this side of (1.8).
- The generalized Nakayama automorphism $\chi:H\to H$ is characterized by $\lambda(uv)=\lambda(\chi(v)u)$ for $u,v\in H$ (Definition 2.1). The distinguished character is $\alpha=\varepsilon\circ\chi:H\to k$ (Definition 2.3); $\alpha^{-1}$ means its convolution inverse, $\alpha\circ S$.

For $\varphi\in H^*$ the actions in (1.2) are $\varphi\rightharpoonup h=\sum h_1\varphi(h_2)$ and $h\leftharpoonup\varphi=\sum\varphi(h_1)h_2$.

**Beattie–Bulacu–Torrecillas, Theorem 2.8.** For each $h\in H$,

$$
S^4(h)=g\bigl((\alpha\rightharpoonup h)\leftharpoonup\alpha^{-1}\bigr)g^{-1}.
$$

Here $S^4$ is composition four times. In the iterated coproduct notation $\sum h_1\otimes h_2\otimes h_3$, the element being conjugated is $\sum\alpha^{-1}(h_1)h_2\alpha(h_3)$. Radford is credited with the finite-dimensional predecessor, recalled as Theorem 1.2; Theorem 2.8 is the authors’ extension to the co-Frobenius setting.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Linear map](../../../modules/linear-map.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)
- [The distinguished grouplike from a normalized integral value](normalized-integrals-and-the-distinguished-grouplike.md)
- [Generalized Nakayama automorphism for a left integral](generalized-nakayama-automorphism.md)
- [The distinguished character of a co-Frobenius Hopf algebra](distinguished-character.md)
- The winding actions (1.2) and convolution on $H^*$, with $(\varphi*\psi)(h)=\sum\varphi(h_1)\psi(h_2)$ and unit $\varepsilon$.

## Proof depends on

- [The Nakayama automorphism in terms of the inverse antipode](nakayama-automorphism-via-inverse-antipode.md)
- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md), for reversal of the coproduct.
- [Convolution inverse of an algebra homomorphism via the antipode](../antipode-properties-and-a-bialgebra-convolution/exists-comp-antipode-conv-mul-eq-one.md), for cancellation of the distinguished character.
- For the reversed coproduct use the antipode $S^{-1}$ and the integral $u\mapsto\lambda(g^{-1}u)$ from (1.8)–(1.9), p. 3, in the comparison of Nakayama automorphisms on p. 6.
- The square of the antipode fixes grouplike elements.

## Expansion

Verify the left-integral equation for the reversed coproduct directly using (1.8). Compute the associated automorphism by translation and by Lemma 2.5 for the reversed coproduct. Compare the two characters, then use the antipode square and convolution cancellation to obtain the stated order of the winding actions.

## Related results

- [Trace series of the antipode](https://github.com/facebookresearch/atlas-lean/blob/8c3272348e6e6b6e30bd92c73e773b9a725a72ab/graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra/trace-series-of-the-antipode.md) studies traces on homogeneous components under grading and characteristic hypotheses, rather than a formula for the image of each element.
- [Unipotence from commuting degree-one elements](../unipotence-from-commuting-degree-one-elements/README.md) bounds iterates of a difference of endomorphisms for a connected graded algebra.

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, [*Radford’s $S^4$ formula for co-Frobenius Hopf algebras*](https://arxiv.org/pdf/math/0511535v2), arXiv:math/0511535v2 (2 June 2006), finite-dimensional attribution, pp. 1–2 and Theorem 1.2, p. 4; actions (1.2)–(1.3), p. 2; co-Frobenius condition and (1.7)–(1.9), p. 3; Definitions 2.1 and 2.3, pp. 4–5; Lemma 2.5, p. 5; Theorem 2.8 and proof, p. 6.
- The [arXiv listing](https://arxiv.org/abs/math/0511535) states that the paper was accepted for publication in the *Journal of Algebra* (v2 dated 2 June 2006; listing read 19 December 2026). Journal edition: [*Journal of Algebra* **307** (2007), no. 1, 330–342](https://doi.org/10.1016/j.jalgebra.2006.06.004), Zbl 1115.16016 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsGroupLikeElem.antipode_antipode`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/GroupLike.lean#L54-L56 "IsGroupLikeElem.antipode_antipode").
