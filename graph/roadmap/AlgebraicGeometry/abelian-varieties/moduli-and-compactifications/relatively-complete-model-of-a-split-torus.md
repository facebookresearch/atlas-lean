# Relatively complete model of a split torus

Let $\tilde G$ be a split torus over $S$ with character group $X$, $Y \subset \tilde G(K)$ a [set of periods](periods-and-polarizations-of-a-split-torus.md) and $\phi$ a [polarization](periods-and-polarizations-of-a-split-torus.md) of $Y$, where $A$, $I$ and $S$ are as in that definition. A *relatively complete model* of $\tilde G$ with respect to $Y$ and $\phi$ consists of an integral scheme $\tilde P$ locally of finite type over $A$ containing $\tilde G$ as an open subscheme, an [invertible sheaf](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md) $\tilde L$ on $\tilde P$, an action of $\tilde G$ on $\tilde P$ and $\tilde L$, written $T_a$ and $T_a^*$ for an $S'$-valued point $a$ of $\tilde G$ and an $S$-scheme $S'$, and an action of $Y$ on $\tilde P$ and $\tilde L$, written $S_y$ and $S_y^*$, such that the conditions below hold. Here an action of $\tilde G$ on $\tilde P$ and $\tilde L$ assigns to every $S$-scheme $S'$ and every $a \in \tilde G(S')$ an automorphism $T_a$ of $\tilde P \times_S S'$ and an isomorphism $T_a^* : T_a^*(\tilde L_{S'}) \to \tilde L_{S'}$, compatibly with base change in $S'$, with $T_{ab} = T_a T_b$ and with the corresponding identity for the $T^*$; an action of $Y$ on $\tilde P$ and $\tilde L$ consists of automorphisms $S_y$ of $\tilde P$ and isomorphisms $S_y^* : S_y^*(\tilde L) \to \tilde L$ with $S_{y+z} = S_y S_z$ and the corresponding identity for the $S^*$; the field of rational functions of $\tilde G$ is the function field of the integral scheme $\tilde G$; and a valuation $v$ of it has a *center* on $\tilde P$ if some point $x \in \tilde P$ has local ring $\mathcal O_{\tilde P, x} \subseteq \mathcal O_v$ with [maximal ideal](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m_v \cap \mathcal O_{\tilde P, x}$, where $\mathcal O_v$ is the valuation ring of $v$ and $\mathfrak m_v$ its maximal ideal.

1. there is an open $\tilde G$-invariant subset $U \subset \tilde P$ of finite type over $S$ with $\tilde P = \bigcup_{y \in Y} S_y(U)$;
2. a valuation $v$ of the field of rational functions of $\tilde G$ with $v \ge 0$ on $A$, of any rank, has a center on $\tilde P$ if and only if for every $\alpha \in X$ there is $y \in Y$ with $v(\mathcal X^\alpha(y) \cdot \mathcal X^\alpha) \ge 0$;
3. the actions of $\tilde G$ and $Y$ on $\tilde P$ extend the translation actions of $\tilde G$ and $Y$ on $\tilde G$;
4. $T_a^* S_y^* = \mathcal X^{\phi(y)}(a) \cdot S_y^* T_a^*$ for all $y \in Y$ and all $S'$-valued points $a$ of $\tilde G$;
5. $\tilde L$ is ample on $\tilde P$, in the sense that the open sets where a section of some power $\tilde L^n$, $n \ge 1$, does not vanish form a basis of the topology of $\tilde P$.

## Depends on

- [Periods and polarizations of a split torus](periods-and-polarizations-of-a-split-torus.md)
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

None.

## Sources

- D. Mumford, "An analytic construction of degenerating abelian varieties over complete rings", *Compositio Math.* 24 (1972), 239–272, <http://www.numdam.org/item?id=CM_1972__24_3_239_0>: Definition 2.1 and its footnote 2.
