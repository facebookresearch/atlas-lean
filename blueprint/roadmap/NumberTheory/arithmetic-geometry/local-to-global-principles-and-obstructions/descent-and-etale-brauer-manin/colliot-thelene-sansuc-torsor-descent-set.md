# Colliot-Thélène–Sansuc torsor descent set

Given a torsor $f \colon Y \to X$ under an algebraic $K$-group $G$, every rational point of $X$ lifts to a unique twisted torsor $f^\sigma \colon Y^\sigma \to X$ ($\sigma \in H^1(K, G)$), defining the adelic descent set $X(\mathbb{A}_K)^f \subseteq X(\mathbb{A}_K)$ containing $X(K)$.

**Definition (Torsor descent partition and descent set).** Let $K$ be a number field, let $X$ be a smooth proper geometrically integral $K$-variety, let $G$ be a linear algebraic group over $K$ (or a finite $K$-group scheme), and let $f \colon Y \to X$ be an fppf $X$-torsor under $G$. For each Galois cohomology class $\sigma \in H^1_{\mathrm{fppf}}(K, G)$, let $f^\sigma \colon Y^\sigma \to X$ denote the twisted torsor under the inner form $G^\sigma$ obtained by twisting $Y$ by a cocycle representing $\sigma$. Then:

1. (**Global partition**) The rational points of $X$ partition as the disjoint union

$$
X(K) = \bigsqcup_{\sigma \in H^1(K, G)} f^\sigma\bigl(Y^\sigma(K)\bigr).
$$

2. (**Adelic descent set**) The **$f$-descent locus** in $X(\mathbb{A}_K)$ is

$$
X(\mathbb{A}_K)^f := \bigcup_{\sigma \in H^1(K, G)} f^\sigma\bigl(Y^\sigma(\mathbb{A}_K)\bigr) \subseteq X(\mathbb{A}_K).
$$

Because $X(K) \subseteq X(\mathbb{A}_K)^f$, emptiness of $X(\mathbb{A}_K)^f$ (i.e. for every $\sigma \in H^1(K, G)$, $Y^\sigma(\mathbb{A}_K) = \emptyset$) constitutes a **descent obstruction** to the Hasse principle on $X$. Moreover, when $X$ is proper and $G$ is a finite $K$-group scheme, only finitely many $\sigma \in H^1(K, G)$ have $Y^\sigma(\mathbb{A}_K) \ne \emptyset$ (by Hermite–Minkowski), so $X(\mathbb{A}_K)^f$ is closed in $X(\mathbb{A}_K)$.

## Depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)
- [Manin's Brauer–Manin pairing and Brauer–Manin set](../brauer-manin-obstruction/brauer-manin-pairing.md)

## Proof depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)

## Sources

- Jean-Louis Colliot-Thélène and Jean-Jacques Sansuc, *La descente sur les variétés rationnelles, II*, Duke Mathematical Journal 54 (1987), no. 2, 375–492, §2–§3, <https://doi.org/10.1215/S0012-7094-87-05420-2>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §5.3, <https://doi.org/10.1017/CBO9780511549588>.
