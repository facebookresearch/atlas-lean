# Harder–Narasimhan filtration of finite flat group schemes

Every commutative finite locally free group scheme $G$ of $p$-power order over $\mathcal{O}_K$ admits a unique Harder–Narasimhan filtration $0 = G_0 \subsetneq G_1 \subsetneq \dots \subsetneq G_r = G$ by closed flat subgroup schemes whose successive quotients are semistable with strictly decreasing slopes in $[0, 1]$.

**Theorem (Fargues, 2010, Théorème 1 — Harder–Narasimhan filtration).** Let $K$ be a complete non-archimedean field of mixed characteristic $(0, p)$ with valuation ring $\mathcal{O}_K$ and valuation $v_p(p) = 1$. Let $G$ be a commutative finite locally free group scheme of $p$-power order over $\mathcal{O}_K$. Call a nonzero $G$ **semistable** if every nonzero closed flat subgroup scheme $H \subseteq G$ satisfies $\mu(H) \le \mu(G)$. Then:

1. (**Existence and uniqueness**) There exists a unique filtration of $G$ by closed flat subgroup schemes

$$
0 = G_0 \subsetneq G_1 \subsetneq \dots \subsetneq G_r = G
$$

such that each quotient $G_i / G_{i-1}$ ($1 \le i \le r$) is semistable and the slopes are strictly decreasing:

$$
1 \ge \mu(G_1 / G_0) > \mu(G_2 / G_1) > \dots > \mu(G_r / G_{r-1}) \ge 0.
$$

2. (**Concave polygon and maximality**) The **Harder–Narasimhan polygon** $\mathrm{HN}(G)$ — the upper convex hull of the points $(\operatorname{ht}(H), \deg(H))$ over all closed flat subgroup schemes $H \subseteq G$ — has breakpoints precisely at $(\operatorname{ht}(G_i), \deg(G_i))$ ($0 \le i \le r$). In particular, $G_1$ is the unique maximal destabilizing subgroup scheme (having maximal slope $\mu_{\max}(G)$ and maximal height among subgroups of slope $\mu_{\max}(G)$).
3. (**Functoriality and Cartier duality**) Every morphism $f \colon G \to H$ of finite flat group schemes over $\mathcal{O}_K$ respects the slope filtration (in particular, $\operatorname{Hom}(G, H) = 0$ whenever $\mu_{\min}(G) > \mu_{\max}(H)$), and the Harder–Narasimhan filtration of the Cartier dual $G^D$ is the dual filtration with slopes $1 - \mu(G_r/G_{r-1}) > \dots > 1 - \mu(G_1/G_0)$.

## Expansion

Fargues's theorem establishes a quasi-abelian category with a slope function on finite flat group schemes over $\mathcal{O}_K$. Required sub-nodes include:

- strictness and monotonicity of $\deg$ along schematic closures and bijective generic-fiber morphisms (Fargues 2010, §4);
- proof of the Harder–Narasimhan axiom for the exact category of finite flat group schemes over $\mathcal{O}_K$ via finiteness of the lattice of generic-fiber subgroups $H_K \subseteq G_K$ (automatically yielding compactness of the polygon vertices);
- compatibility of the Harder–Narasimhan filtration with Cartier duality and base change along ramified extensions $\mathcal{O}_L / \mathcal{O}_K$.

## Depends on

- [Fargues's degree and slope of a finite flat group scheme](fargues-degree-and-slope-of-finite-flat-group-schemes.md)
- [Tate's full-faithfulness theorem for p-divisible groups](tate-full-faithfulness-for-p-divisible-groups.md)

## Proof depends on

- [Fargues's degree and slope of a finite flat group scheme](fargues-degree-and-slope-of-finite-flat-group-schemes.md)
- [Connected–étale exact sequence for finite flat group schemes](connected-etale-exact-sequence.md)

## Sources

- Laurent Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*, Journal für die reine und angewandte Mathematik 645 (2010), 1–39, Théorème 1 and §5, <https://doi.org/10.1515/CRELLE.2010.058>.
