# Coupling-based invertible networks are universal diffeomorphism approximators

Invertible networks built from affine coupling layers and invertible affine maps approximate every C^2 diffeomorphism defined on an open set diffeomorphic to R^d, in L^p on compact subsets, and are therefore distributionally universal.

**Theorem (coupling-based invertible networks are universal).** Let $d \ge 2$ and let $\mathrm{Aff} = \{ x \mapsto A x + b : A \in GL(d), \ b \in \mathbb{R}^d \}$ be the invertible affine maps, including orientation-reversing ones. For a set $\mathcal{G}$ of invertible maps, $\mathrm{INN}_{\mathcal{G}} = \{ W_1 \circ g_1 \circ \cdots \circ W_n \circ g_n : n \in \mathbb{N}, g_i \in \mathcal{G}, W_i \in \mathrm{Aff} \}$. For a class $\mathcal{H}$ of functions $\mathbb{R}^{d-1} \to \mathbb{R}$, the single-coordinate affine coupling layers are

$$
\Psi_{s,t}(x) = \bigl( x_{\le d-1}, \ x_d \exp\bigl( s(x_{\le d-1}) \bigr) + t(x_{\le d-1}) \bigr), \qquad s, t \in \mathcal{H},
$$

and $\mathcal{H}$-ACF is the set of these maps. Let $\mathcal{D}^2$ be the set of $C^2$ diffeomorphisms $f : U_f \to f(U_f) \subseteq \mathbb{R}^d$ whose domain $U_f \subseteq \mathbb{R}^d$ is open and $C^2$-diffeomorphic to $\mathbb{R}^d$. A model $\mathcal{M}$ is an $L^p$-universal approximator for $\mathcal{D}^2$ if for every $f \in \mathcal{D}^2$, every compact $K \subset U_f$ and every $\varepsilon > 0$ some $g \in \mathcal{M}$ has $\bigl( \int_K \|f - g\|^p \bigr)^{1/p} < \varepsilon$, and a sup-universal approximator if the same holds with $\sup_K \|f - g\|$; it is a distributional universal approximator if for every absolutely continuous $\mu$ and every probability measure $\nu$ on $\mathbb{R}^d$ some sequence $g_i \in \mathcal{M}$ has $(g_i)_\sharp \mu \to \nu$ weakly.

1. (Equivalence.) Let $p \in [1, \infty)$. If all elements of $\mathcal{G}$ are piecewise $C^1$ diffeomorphisms, then $L^p$-universality of $\mathrm{INN}_{\mathcal{G}}$ for $\mathcal{D}^2$, for smooth increasing triangular maps of $\mathbb{R}^d$, and for compactly supported smooth diffeomorphisms changing only the last coordinate are equivalent. If all elements of $\mathcal{G}$ are locally bounded, the same holds for sup-universality.
2. ($L^p$-universality of coupling networks.) If $\mathcal{H}$ is a sup-universal approximator for $C_c^\infty(\mathbb{R}^{d-1})$ consisting of piecewise $C^1$ functions, for instance ReLU multilayer perceptrons, then $\mathrm{INN}_{\mathcal{H}\text{-ACF}}$ is an $L^p$-universal approximator for $\mathcal{D}^2$ for every $p \in [1, \infty)$.
3. (Distributional universality.) Under the conditions of item 2, $\mathrm{INN}_{\mathcal{H}\text{-ACF}}$ is a distributional universal approximator.

The connectedness built into $\mathcal{D}^2$ matters for sup-approximation by a single invertible map: on the union of two disjoint balls, the map equal to the identity on one ball and to a reflection on the other cannot be approximated uniformly on compact subballs by one homeomorphism of $\mathbb{R}^d$, which has a single orientation.

## Expansion

Item 1 reduces approximation of a general $C^2$ diffeomorphism to approximation of increasing triangular maps and then of maps changing one coordinate, by a decomposition of diffeomorphisms of $\mathbb{R}^d$ into compositions of such maps and affine maps, and uses the regularity of $\mathcal{G}$ to pass approximations through compositions. Item 2 builds compactly supported single-coordinate diffeomorphisms from coupling layers with universal $s, t$, and item 3 combines this with the existence of a triangular transport map between absolutely continuous laws. Pages needed: the classes $\mathcal{D}^2$ and triangular maps, the composition-compatibility lemma for approximations, the decomposition of diffeomorphisms, the coupling-layer construction of single-coordinate maps, and the triangular transport map.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Teshima, I. Ishikawa, K. Tojo, K. Oono, M. Ikeda and M. Sugiyama, *Coupling-based invertible neural networks are universal diffeomorphism approximators*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 2020; numbering of arXiv:2006.11469v2, Definitions 1-4 and Theorems 1, 2 and 3. <https://arxiv.org/abs/2006.11469v2>
