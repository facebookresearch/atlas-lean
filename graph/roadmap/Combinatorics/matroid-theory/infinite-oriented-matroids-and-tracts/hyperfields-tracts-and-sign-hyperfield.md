# Hyperfields, tracts, and the sign hyperfield

A hyperfield generalizes a field by allowing multivalued addition, and a Baker–Bowler tract $(G, N_G)$ further abstracts the zero-sum relations on a multiplicative abelian group $G$; the sign hyperfield $\mathbb{S} = \{0, 1, -1\}$ sits inside both frameworks and encodes oriented matroid sign arithmetic.

**Canonical hypergroup and hyperfield.** A **canonical hypergroup** $(H, \boxplus, 0)$ is a set $H$ with a commutative, associative multivalued operation $\boxplus \colon H \times H \to \mathcal{P}(H) \setminus \{\emptyset\}$ (extended to subsets by $A \boxplus B = \bigcup_{a \in A,\, b \in B} (a \boxplus b)$) satisfying: (H0) $0 \boxplus x = \{x\}$ for all $x \in H$; (H1) every $x \in H$ has a unique hyperinverse $-x \in H$ with $0 \in x \boxplus (-x)$; and (H2) reversibility, $x \in y \boxplus z \iff z \in x \boxplus (-y)$. A **hyperring** $(R, \odot, \boxplus, 1, 0)$ equips a commutative monoid $(R, \odot, 1)$ and canonical hypergroup $(R, \boxplus, 0)$ with absorption $0 \odot x = 0$ and distributivity $a \odot (x \boxplus y) = (a \odot x) \boxplus (a \odot y)$. A **hyperfield** is a hyperring in which $1 \neq 0$ and every $x \in R \setminus \{0\}$ has a multiplicative inverse. A hyperfield $H$ is **doubly distributive** if $(x \boxplus y)(z \boxplus t) = xz \boxplus xt \boxplus yz \boxplus yt$ for all $x, y, z, t \in H$, and **stringent** if $|a \boxplus b| = 1$ whenever $a \neq -b$.

**Sign hyperfield $\mathbb{S}$.** The **sign hyperfield** has underlying set $\mathbb{S} = \{0, 1, -1\}$, usual multiplication on $\{-1, 0, 1\}$, and hyperaddition

$$
0 \boxplus x = \{x\}, \qquad 1 \boxplus 1 = \{1\}, \qquad (-1) \boxplus (-1) = \{-1\}, \qquad 1 \boxplus (-1) = \{0, 1, -1\}.
$$

$\mathbb{S}$ is doubly distributive (Baker–Bowler 2019, §3.13) and stringent (Bowler–Pendavingh 2026, §4.1). Other canonical examples include the **Krasner hyperfield** $\mathbb{K} = \{0, 1\}$ ($1 \boxplus 1 = \{0, 1\}$) and the **tropical hyperfield** $\mathbb{T}$.

**Tract.** A **tract** (Baker–Bowler 2019) is a pair $F = (G, N_G)$ consisting of an abelian group $G$ (written multiplicatively, with $F := G \cup \{0\} \subset \mathbb{N}[G]$) and a subset $N_G \subseteq \mathbb{N}[G]$ (the **null set**) satisfying:

- **(T0)** $0 \in N_G$.
- **(T1)** $1 \notin N_G$.
- **(T2)** There is a unique element $\varepsilon \in G$ (written $-1$) such that $1 + \varepsilon \in N_G$.
- **(T3)** $g \cdot x \in N_G$ for all $g \in G$ and $x \in N_G$.

A **tract homomorphism** $f \colon (G, N_G) \to (G', N_{G'})$ is a group homomorphism $G \to G'$ (extended by $f(0) = 0$) whose $\mathbb{N}$-linear extension sends $N_G$ into $N_{G'}$. Every hyperfield $H$ defines a tract $(H^\times, N_{H^\times})$ with null set

$$
N_{H^\times} = \left\{\sum_{i=1}^k g_i \in \mathbb{N}[H^\times] : 0 \in g_1 \boxplus \cdots \boxplus g_k\right\},
$$

and every [Dress–Wenzel fuzzy ring](dress-wenzel-fuzzy-rings.md) $(K; +; \cdot; \varepsilon; K_0)$ defines a tract $(K^*, \pi^{-1}(K_0))$, where $\pi \colon \mathbb{N}[K^*] \to K$ evaluates a formal sum of units in $K$. In particular, the **sign tract** is the tract associated to the sign hyperfield $\mathbb{S}$, and $\operatorname{sign} \colon \mathbb{R} \to \mathbb{S}$ is a tract homomorphism (Anderson 2019, Example 1.8(3)).

## Depends on

- [Dress–Wenzel fuzzy rings and matroids with coefficients](dress-wenzel-fuzzy-rings.md)

## Proof depends on

None.

## Sources

- Matthew Baker and Nathan Bowler, "Matroids over partial hyperstructures", *Advances in Mathematics* 343 (2019), 821–863, <https://doi.org/10.1016/j.aim.2018.12.004>; read as arXiv:1709.09707v2, §§1.1, 2.1–2.4 (Examples 2.10, 2.11, and 2.13), 2.7, 3.13, and Appendix B, <https://arxiv.org/abs/1709.09707v2>.
- Laura Anderson, "Vectors of matroids over tracts", *Journal of Combinatorial Theory, Series A* 161 (2019), 236–270, <https://doi.org/10.1016/j.jcta.2018.08.002>; read as arXiv:1607.04868v4, §1.1, <https://arxiv.org/abs/1607.04868v4>.
- Nathan Bowler and Rudi A. Pendavingh, "Perfect matroids over skew hyperfields", *European Journal of Combinatorics* 134 (2026), 104327, <https://doi.org/10.1016/j.ejc.2025.104327>; read as arXiv:1908.03420v3 ("Perfect matroids over hyperfields"), §4.1 and Corollary 34, <https://arxiv.org/abs/1908.03420v3>.
