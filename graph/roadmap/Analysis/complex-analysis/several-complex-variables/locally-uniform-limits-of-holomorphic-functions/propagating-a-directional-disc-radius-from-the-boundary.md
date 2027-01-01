# Propagating a directional disc radius from the boundary

Let $U\subsetneq\mathbb C^n$ be a domain with the following compactness property. For any family of closed analytic discs in $U$, if the union of their boundary images has compact closure in $U$, then the union of their full images also has compact closure in $U$. A closed analytic disc here is a continuous map on a closed plane disc, nonconstant and holomorphic on its interior. A boundary image means the image of the parameter circle.

For a unit vector $c\in\mathbb C^n$ let $\rho_c(z)$ be the supremum of those $r>0$ for which $z+\eta c\in U$ whenever $|\eta|<r$; this radius may be infinite. Let $\Delta$ be a plane disc with $a+b\xi\in U$ for every $\xi\in\overline\Delta$, where $a,b\in\mathbb C^n$. Suppose $h$ is real and harmonic on a neighborhood of $\overline\Delta$. Then

$$\rho_c(a+b\xi)\ge e^{-h(\xi)}\quad(\xi\in\partial\Delta)
\quad\Longrightarrow\quad
\rho_c(a+b\xi)\ge e^{-h(\xi)}\quad(\xi\in\overline\Delta).$$

The direction $c$ of the displaced discs need not be the direction $b$ of the disc of centers. The conclusion concerns an **open** disc of radius $e^{-h(\xi)}$: it makes no assertion at that radius about its rim.

## Depends on

- [Closed analytic discs and the compactness condition for their images](../pseudoconvex-domains/analytic-discs-and-boundary-distance/closed-analytic-discs.md): the closed analytic discs and the disc compactness condition assumed of $U$.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md) and [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a connected open subset of $\mathbb C^n$, and a neighborhood of $\overline\Delta$ is an open set containing it.
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md), [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md) and [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): respectively for $\overline\Delta$ and compact closure in $U$, for the interior of the parameter disc, and for $\partial\Delta$.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): a closed analytic disc is continuous on the closed parameter disc.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): $c$ is a unit vector for the norm of $\mathbb C^n$.
- [Closed unit disc in the complex plane](../../../../Topology/manifolds-geometric-topology/classification-of-surfaces/closed-unit-disc.md): a translation and positive scaling give the closed parameter disc and its circle.
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): compact closure in $U$ means that the ambient closure is compact and contained in $U$.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): the allowed radii at a center are downward closed; if their supremum is infinite all finite radii are allowed.
- [Is Harmonic On](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity means being $C^2$ with vanishing ordinary planar Laplacian.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy of a parametrized disc is complex differentiability on its interior.

## Proof depends on

- [Harmonic functions on simply connected domains are real parts](../../../potential-theory/exists-differentiable-on-re-eq-of-harmon.md): take a slightly larger concentric disc on which $h$ is harmonic. It is simply connected, so there is a holomorphic $f$ there with $h=\operatorname{Re}f$. For $|t|<1$ put $\Phi_t(\xi)=a+b\xi+t e^{-f(\xi)}c$. These maps are holomorphic in $\xi$ and jointly continuous in the parameters. On the circle the displacement has modulus $|t|e^{-h(\xi)}<e^{-h(\xi)}$, so every boundary image is in $U$, even if the radius bound is an equality.
- [Generalized tube lemma for a product of two compact sets](../../../../Topology/compactness/generalized-tube-lemma.md): let $A$ consist of those $t$ in the open unit disc for which $\Phi_t(\overline\Delta)\subset U$. It contains $0$. The preimage of $U$ under $(t,\xi)\mapsto\Phi_t(\xi)$ is relatively open and contains $\{t\}\times\overline\Delta$ for every $t\in A$. Compactness of the closed parameter disc gives a whole neighborhood of $t$ in $A$.
- [The image of a compact subset under a map continuous on it](../../../../Topology/compactness/compact-subsets/image-of-compact-subset.md): if $t_j\in A$ tends to $t$ with $|t|<1$, the image of $(\{t_j:j\ge1\}\cup\{t\})\times\partial\Delta$ is compact and contained in $U$. Only apply the disc compactness hypothesis to the **already contained** nonconstant discs $\Phi_{t_j}$. Their full images have compact closure in $U$; the images of constant discs are already in the compact boundary set. The union of these two compact sets contains every limit $\Phi_t(\xi)=\lim_j\Phi_{t_j}(\xi)$. Hence $t\in A$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the relatively open and closed nonempty set $A$ is the whole parameter disc. For fixed $\xi$, multiplication by the nonzero $e^{-f(\xi)}$ takes $|t|<1$ onto $|\eta|<e^{-h(\xi)}$. Thus every such displacement lies in $U$, which is exactly the radius comparison.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=93), v4.5 (December 9, 2026), §2.5, proof of Theorem 2.5.6, (iv) ⇒ (i), pp. 92–93 and Figure 2.15. The comparison is the disc-deformation step after reducing to harmonic functions defined past the circle. For the closed analytic disc convention see Definition 1.4.5, p. 34.
