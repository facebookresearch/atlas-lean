# Sign hyperfield unification and duality of matroids over tracts

Over any tract with involution, weak and strong $F$-matroids admit involutive Grassmann–Plücker duality; over the sign hyperfield $\mathbb{S}$, perfectness collapses weak and strong $\mathbb{S}$-matroids into a single class canonically equivalent to finite oriented matroids, while the sign fuzzy ring extends sign-coefficient duality to infinite ground sets.

Let $E$ be a nonempty finite set of cardinality $m$, and let $F = (G, N_G)$ be a [tract](hyperfields-tracts-and-sign-hyperfield.md) equipped with an involution $x \mapsto \bar{x}$ preserving $N_G$.

**Duality over tracts.** Fix a linear ordering on $E$. Every rank-$r$ weak (resp. strong) [$F$-matroid](matroids-over-tracts.md) $M$ on $E$ with $F$-circuit set $\mathcal{C}$ and weak (resp. strong) Grassmann–Plücker function $\varphi$ admits a unique rank-$(m - r)$ weak (resp. strong) dual $F$-matroid $M^*$ on $E$ with Grassmann–Plücker function

$$
\varphi^*(x_1, \dots, x_{m-r}) = \operatorname{sgn}(x_1, \dots, x_{m-r}, x'_1, \dots, x'_r)\,\overline{\varphi(x'_1, \dots, x'_r)},
$$

where $(x'_1, \dots, x'_r)$ is any ordering of $E \setminus \{x_1, \dots, x_{m-r}\}$, satisfying $\underline{M^*} = (\underline{M})^*$ and $(M^*)^* = M$. For a **strong** $F$-matroid $M$, the dual $F$-circuit set is given by full orthogonality:

$$
\mathcal{C}(M^*) = \min_{\subseteq}(\mathcal{C}^\perp \setminus \{0\}).
$$

For a **weak** $F$-matroid $M$, $\mathcal{C}(M^*)$ satisfies the restricted orthogonality condition that $X \perp Y$ whenever $|\underline{X} \cap \underline{Y}| \le 3$ (while full orthogonality $\mathcal{C}(M^*) \subseteq \mathcal{C}^\perp$ characterizes strong $F$-matroids).

**Perfectness and sign hyperfield unification.** Every doubly distributive hyperfield (and every stringent hyperfield, including $\mathbb{K}$, $\mathbb{S}$, $\mathbb{T}$, and every field $K$; Bowler–Pendavingh prove the same for left matroids over stringent skew hyperfields) yields a perfect tract over which weak and strong $F$-matroids coincide. In particular, over the sign hyperfield $\mathbb{S}$:

- Finite weak and strong $\mathbb{S}$-matroids coincide and stand in canonical duality-preserving bijection with finite oriented matroids in their signed-circuit, chirotope, and signed-vector/covector formulations (via $\mathcal{V}(M) = (\mathcal{C}^*)^\perp$ and $\mathcal{V}^*(M) = \mathcal{C}^\perp$).
- Over $\mathbb{K}$, $\mathbb{K}$-matroids recover unoriented finite matroids; over a field $K$, $K$-matroids recover $K$-linear subspaces of $K^E$; and push-forward along the tract homomorphism $\operatorname{sign} \colon \mathbb{R} \to \mathbb{S}$ maps every real linear subspace of $\mathbb{R}^E$ to its realizable oriented matroid.
- The fuzzy ring $\mathbb{R} // \mathbb{R}_+$ corresponding to oriented matroids (Dress 1986; Wenzel 2021, Examples 2.8 and Definition 5.7) extends sign-coefficient orthogonality and duality to finitary and arbitrary-rank dual pairs of [infinite oriented matroids](infinite-signed-circuit-and-covector-axioms.md).

## Proof idea

The permutation-sign formula for $\varphi^*$ transforms the 3-term (resp. full) $F$-Plücker relations for $\varphi$ into those for $\varphi^*$, yielding $(M^*)^* = M$ and $\underline{M^*} = (\underline{M})^*$, and Baker–Bowler (2019, §§4.7–4.8, Theorem 4.18) establish the dual-pair bijection with full orthogonality in the strong case and the weak dual-pair condition (DP3)' (orthogonality on intersections of size at most $3$) in the weak case. Constructing a fuzzy ring from any doubly distributive hyperfield (Baker–Bowler 2019, §3.13) and applying Dress–Wenzel's perfectness theorem (1992) proves that weak and strong $F$-matroids coincide over doubly distributive hyperfields (Baker–Bowler 2019, §§3.13 and 4.10; extended to stringent skew hyperfields by Bowler–Pendavingh 2026, read as arXiv:1908.03420v3, Corollary 34). For $F = \mathbb{S}$, the 3-term $\mathbb{S}$-Plücker relations coincide with the 3-term chirotope relations, $\mathbb{S}$-orthogonality coincides with signed orthogonality $X \perp Y$, and Anderson (2019, §5.3) proves that $\mathbb{S}$-vector sets coincide with oriented-matroid signed-vector systems; push-forward along $\operatorname{sign} \colon \mathbb{R} \to \mathbb{S}$ takes Plücker coordinates of real subspaces to realizable chirotopes, while Dress (1986) and Wenzel (2021) supply the fuzzy-ring dual-pair theory over $\mathbb{R} // \mathbb{R}_+$ on infinite ground sets.

## Depends on

- [Weak and strong matroids over tracts](matroids-over-tracts.md)
- [Cryptomorphic equivalence of signed circuits and chirotopes](../oriented-matroid-axioms-and-duality/cryptomorphic-equivalence-circuits-and-chirotopes.md)
- [Cryptomorphic equivalence of circuits, vectors, covectors, and topes](../oriented-matroid-axioms-and-duality/cryptomorphic-equivalence-circuits-vectors-covectors.md)
- [Infinite oriented matroids via orthogonal dual pairs](infinite-signed-circuit-and-covector-axioms.md)

## Proof depends on

- [Weak and strong matroids over tracts](matroids-over-tracts.md)
- [Dress–Wenzel fuzzy rings and matroids with coefficients](dress-wenzel-fuzzy-rings.md)
- [Exact dual of a finite oriented matroid](../oriented-matroid-axioms-and-duality/exact-dual-oriented-matroid.md)
- [Cryptomorphic equivalence of signed circuits and chirotopes](../oriented-matroid-axioms-and-duality/cryptomorphic-equivalence-circuits-and-chirotopes.md)
- [Cryptomorphic equivalence of circuits, vectors, covectors, and topes](../oriented-matroid-axioms-and-duality/cryptomorphic-equivalence-circuits-vectors-covectors.md)

## Sources

- Matthew Baker and Nathan Bowler, "Matroids over partial hyperstructures", *Advances in Mathematics* 343 (2019), 821–863, <https://doi.org/10.1016/j.aim.2018.12.004>; read as arXiv:1709.09707v2, §§3.7–3.10 (Examples 3.30–3.33), 3.13, and 4.7–4.10 (Theorem 4.18), <https://arxiv.org/abs/1709.09707v2>.
- Laura Anderson, "Vectors of matroids over tracts", *Journal of Combinatorial Theory, Series A* 161 (2019), 236–270, <https://doi.org/10.1016/j.jcta.2018.08.002>; read as arXiv:1607.04868v4, §§2 and 5.3, <https://arxiv.org/abs/1607.04868v4>.
- Andreas W. M. Dress and Walter Wenzel, "Perfect matroids", *Advances in Mathematics* 91(2) (1992), 158–208, <https://doi.org/10.1016/0001-8708(92)90015-D>.
- Nathan Bowler and Rudi A. Pendavingh, "Perfect matroids over skew hyperfields", *European Journal of Combinatorics* 134 (2026), 104327, <https://doi.org/10.1016/j.ejc.2025.104327>; read as arXiv:1908.03420v3 ("Perfect matroids over hyperfields"), §4.1 and Corollary 34, <https://arxiv.org/abs/1908.03420v3>.
- Andreas W. M. Dress, "Duality theory for finite and infinite matroids with coefficients", *Advances in Mathematics* 59(2) (1986), 97–123, <https://doi.org/10.1016/0001-8708(86)90047-2>.
- Walter Wenzel, "Dual Pairs of Matroids with Coefficients in Finitary Fuzzy Rings of Arbitrary Rank", *Mathematica Pannonica* 27_NS1(1) (2021), 48–60, <https://doi.org/10.1556/314.2020.00006>.
