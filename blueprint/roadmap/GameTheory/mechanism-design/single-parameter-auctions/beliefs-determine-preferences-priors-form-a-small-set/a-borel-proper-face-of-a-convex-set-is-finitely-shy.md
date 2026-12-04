# A Borel proper face of a convex set is finitely shy

Let $C$ be a completely metrizable convex subset of a real topological vector space $X$ such that, for all $c \neq c'$ in $C$ and every $A \subseteq \mathbb{R}$, the set $\{\alpha(c - c') : \alpha \in A\}$ is a Borel subset of $X$ if and only if $A$ is a Borel subset of $\mathbb{R}$. Then every Borel set $F \subseteq C$ that is a [proper face](faces-of-convex-sets.md) of $C$ is [finitely shy](finitely-shy-sets.md) in $C$, with a one-dimensional subspace $H$ witnessing it.

## Proof sketch

Fix $g \in C \setminus F$ and $f \in F$, and let $H = \{\alpha(g - f) : \alpha \in \mathbb{R}\}$. The segment $\{\alpha g + (1 - \alpha) f : \alpha \in [0, 1]\}$ lies in $C$, so $(C - f) \cap H$ has positive measure. Each translate $F + x$ meets $H$ in at most one point: two points $f_1 + x = \alpha_1(g - f)$ and $f_2 + x = \alpha_2(g - f)$ with $\alpha_1 > \alpha_2$ would write one convex combination of $f_1$ and $f$ as a convex combination of $f_2$ and $g$, and the face property would put $g$ in $F$.

## Depends on

- [Faces of convex sets](faces-of-convex-sets.md)
- [Finitely shy sets](finitely-shy-sets.md)

## Proof depends on

None.

## Sources

- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x, Section 3.2, Lemma 1 and its proof (pp. 224–225), and Remark 4 (p. 225).
