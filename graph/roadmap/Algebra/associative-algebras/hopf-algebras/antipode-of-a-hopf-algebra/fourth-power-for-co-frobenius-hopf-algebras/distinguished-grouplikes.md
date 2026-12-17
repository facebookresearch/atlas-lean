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

- The scalars form a [Field](../../../../rings-and-fields/field.md). The underlying structures are `HopfAlgebra k H` and the linear dual `Module.Dual k H`. Only the convolution algebra structure on the full dual is used: $(\varphi*\psi)(h)=\sum\varphi(h_1)\psi(h_2)$ with unit $\varepsilon$.
- `IsGroupLikeElem k g` gives the coproduct and counit equations for $g$; its inverse in $H$ is $S(g)$. In contrast, [Convolution inverse of an algebra homomorphism via the antipode](../antipode-properties-and-a-bialgebra-convolution/exists-comp-antipode-conv-mul-eq-one.md) gives the inverse of the character $\alpha$. Calling $\alpha$ distinguished grouplike does not require a coproduct on all of $H^*$.

## Proof depends on

- Lemma 2.5 uses the one-dimensional space of left integrals and the bijections in (1.7) to identify $\chi(h)=\sum S^{-2}(h_1)\alpha(h_2)$, where $S^{-1}$ denotes the inverse of the bijective antipode (pp. 2–3, 5).
- For $H^{\mathrm{cop}}$ the coproduct is reversed and the antipode is $S^{-1}$, in accord with [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md); computing its Nakayama automorphism from the left integral $u\mapsto\lambda(g^{-1}u)$ and again by Lemma 2.5 gives $g\chi(h)g^{-1}=\sum\alpha(h_1)S^2(h_2)$, from which the formula follows (p. 6).

## Expansion

Formalize the left-integral identities defining $g$ and $\chi$, then state the fourth-iterate identity with the two actions expanded in the iterated coproduct.

## Related results

- [Trace series of the antipode](https://github.com/facebookresearch/atlas-lean/blob/8c3272348e6e6b6e30bd92c73e773b9a725a72ab/graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra/trace-series-of-the-antipode.md) studies traces on homogeneous components under grading and characteristic hypotheses, rather than a formula for the image of each element.
- [Bounds on powers of the difference between the identity and the antipode square](https://github.com/facebookresearch/atlas-lean/blob/3ba7d7d41356564f7fc8097c3b5713348bd1aa58/graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra/unipotence-from-commuting-degree-one-elements/powers-of-the-antipode-square-difference.md) bounds iterates of a difference of endomorphisms for a connected graded algebra.

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, *Radford’s $S^4$ formula for co-Frobenius Hopf algebras*, *Journal of Algebra* **307** (2007), no. 1, 330–342. DOI `10.1016/j.jalgebra.2006.06.004`; Zbl 1115.16016. Locators for [arXiv:math/0511535v2](https://arxiv.org/abs/math/0511535v2): finite-dimensional attribution and aim pp. 1–2; winding actions (1.2) p. 2; co-Frobenius condition and (1.7)–(1.9) p. 3; Definitions 2.1 and 2.3 pp. 4–5; Lemma 2.5 p. 5; Theorem 2.8, identified as the main result, and its proof p. 6.
