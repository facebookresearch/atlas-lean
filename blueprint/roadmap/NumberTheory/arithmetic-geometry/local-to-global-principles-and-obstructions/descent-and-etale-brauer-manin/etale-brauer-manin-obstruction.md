# Étale Brauer–Manin obstruction

Combining finite étale descent with the Brauer–Manin obstruction on every twisted covering defines the étale Brauer–Manin set $X(\mathbb{A}_K)^{\mathrm{\acute{e}t},\operatorname{Br}} \subseteq X(\mathbb{A}_K)^{\operatorname{Br}}$, which can strictly refine the Brauer–Manin obstruction for non-simply-connected varieties.

**Definition (Étale Brauer–Manin set).** Let $K$ be a number field and let $X$ be a proper $K$-variety. For each finite $K$-group scheme $G$ and each finite étale torsor $f \colon Y \to X$ under $G$, define the **$f$-Brauer–Manin locus**

$$
X(\mathbb{A}_K)^{f, \operatorname{Br}} := \bigcup_{\sigma \in H^1(K, G)} f^\sigma\Bigl(Y^\sigma(\mathbb{A}_K)^{\operatorname{Br}}\Bigr) \subseteq X(\mathbb{A}_K)^f.
$$

The **étale Brauer–Manin set** of $X$ is the intersection over all finite $K$-group schemes $G$ and all finite étale $G$-torsors $f \colon Y \to X$:

$$
X(\mathbb{A}_K)^{\mathrm{\acute{e}t}, \operatorname{Br}} := \bigcap_{f \colon Y \to X} X(\mathbb{A}_K)^{f, \operatorname{Br}}.
$$

Since every $P \in X(K)$ lifts to $Y^\sigma(K) \subseteq Y^\sigma(\mathbb{A}_K)^{\operatorname{Br}}$ for some $\sigma \in H^1(K, G)$ and the trivial torsor $\mathrm{id} \colon X \to X$ is included in the intersection, one has the nested chain of closed subsets

$$
X(K) \subseteq \overline{X(K)} \subseteq X(\mathbb{A}_K)^{\mathrm{\acute{e}t}, \operatorname{Br}} \subseteq X(\mathbb{A}_K)^{\operatorname{Br}} \subseteq X(\mathbb{A}_K).
$$

## Remarks

Even the étale Brauer–Manin obstruction does not explain all failures of the Hasse principle for smooth projective varieties: Poonen (2010) constructed a smooth projective threefold $X/\mathbb{Q}$ with $X(\mathbb{A}_{\mathbb{Q}})^{\mathrm{\acute{e}t}, \operatorname{Br}} \ne \emptyset$ and $X(\mathbb{Q}) = \emptyset$, and Harpaz–Skorobogatov (2014) constructed smooth projective surfaces with the same property.

## Depends on

- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md)
- [Global reciprocity and the Brauer–Manin inclusion](../brauer-manin-obstruction/manin-reciprocity-inclusion.md)

## Proof depends on

- [Colliot-Thélène–Sansuc torsor descent set](colliot-thelene-sansuc-torsor-descent-set.md)
- [Global reciprocity and the Brauer–Manin inclusion](../brauer-manin-obstruction/manin-reciprocity-inclusion.md)

## Sources

- Bjorn Poonen, *Insufficiency of the Brauer–Manin obstruction applied to étale covers*, Annals of Mathematics (2) 171 (2010), no. 3, 2157–2169, §1, <https://doi.org/10.4007/annals.2010.171.2157>.
- Yonatan Harpaz and Alexei N. Skorobogatov, *Singular curves and the étale Brauer–Manin obstruction for surfaces*, Annales Scientifiques de l'École Normale Supérieure (4) 47 (2014), no. 4, 765–778, <https://doi.org/10.24033/asens.2226>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.5, <https://doi.org/10.1090/gsm/186>.
