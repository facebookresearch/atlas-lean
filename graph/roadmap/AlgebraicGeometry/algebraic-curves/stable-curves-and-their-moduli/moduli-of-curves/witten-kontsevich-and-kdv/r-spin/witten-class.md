# Witten's class and the $r$-spin cohomological field theory

Fix an integer $r\ge 2$. For integers $g,n\ge 0$ with $2g-2+n>0$ and twists $0\le a_i\le r-2$, put

$$
D=\frac{(r-2)(g-1)+\sum_i a_i}{r}.
$$

Write $p:\overline{\mathcal M}^{1/r}_{g,\mathbf a}\to\overline{\mathcal M}_{g,n}$ for the forgetful map, $\pi$ for the universal spin curve and $S$ for its universal twisted root. For an admissible twist vector, Witten's virtual class $c_W^{\mathrm{spin}}$ on the spin stack has complex codimension $D$. In genus zero it is the top Chern class of $(R^1\pi_* S)^\vee$; in higher genus the class is the virtual one, not a presumed vector bundle formula.

**Theorem.** On the rational vector space with basis $v_0,\ldots,v_{r-2}$, the normalized classes

$$
W^r_{g,n}(v_{a_1},\ldots,v_{a_n})=r^{1-g}p_*c_W^{\mathrm{spin}}
$$

form a cohomological field theory with flat unit $v_0$ and metric $\eta(v_a,v_b)=\delta_{a+b,r-2}$. They lie in $H^{2D}(\overline{\mathcal M}_{g,n},\mathbb Q)$ for integral $D\ge 0$ and are zero for nonintegral or negative $D$. An insertion of twist $r-1$ gives zero. For $r=2$ the value on copies of $v_0$ is $1$.

## Depends on

- [Twisted $r$-spin curves](twisted-curves.md)
- [The universal curve and forgetful map](../../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Axioms for a cohomological field theory](../../cohfts-and-frobenius-manifolds/cohomological-field-theory-axioms.md)

## Proof depends on

- [Twisted $r$-spin curves](twisted-curves.md)
- [Boundary clutching morphisms](../../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Compatibility of gluing and forgetting markings](../../stable-curves-and-deligne-mumford/stabilization-and-gluing-compatibility-for-forgetful-maps.md)

## Expansion

Separate the constructions of Polishchuk–Vaintrob (2001) and Chiodo (2006) of the virtual class, its agreement with the genus-zero Euler class, Ramond vanishing, and the two gluing identities and unit identity for the normalized pushforward.

## Sources

- [A. Buryak, E. Clader and R. J. Tessler, *Closed extended $r$-spin theory and the Gelfand–Dickey wave function* (arXiv:1710.04829v3, §2, p. 4, construction credits, (2.4) and Remark 2.1)][buryak2019closed].
- [T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies* (arXiv:math/9905034v4, Theorem 3.8 and Corollary 3.9, (33)–(34), pushforward convention under the virtual class axioms)][jarvis2001higher].
- [C. Faber, S. Shadrin and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture* (arXiv:math/0612510v3, §1.2, p. 5; §4.1, properties 1–3 and homogeneity, pp. 26–27)][faber2010tautological].
- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, §1, p. 2, and §2.2, (2.16)–(2.17) and discussion of higher genus on p. 9)][charbonnier2024shifted].
- A. Polishchuk and A. Vaintrob, *Algebraic construction of Witten's top Chern class*, in *Advances in Algebraic Geometry Motivated by Physics*, Contemp. Math. 276, AMS, 2001, pp. 229–249, [https://doi.org/10.1090/conm/276/04523](https://doi.org/10.1090/conm/276/04523).

[buryak2019closed]: https://arxiv.org/abs/1710.04829v3
[jarvis2001higher]: https://arxiv.org/abs/math/9905034v4
[faber2010tautological]: https://arxiv.org/abs/math/0612510v3
[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
