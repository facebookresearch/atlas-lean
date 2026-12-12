# Debreu's continuous utility representation theorem

A continuous complete preorder on a second-countable space, or on a connected separable space, has a continuous real-valued utility representation.

**Setting.** Let $X$ be a topological space and $\succsim$ a binary relation on $X$ that is complete ($x \succsim y$ or $y \succsim x$ for all $x, y \in X$) and transitive. The relation $\succsim$ is *continuous* if for every $x \in X$ the upper contour set $\{y \in X : y \succsim x\}$ and the lower contour set $\{y \in X : x \succsim y\}$ are closed in $X$. A function $u\colon X \to \mathbb{R}$ *represents* $\succsim$ if $x \succsim y \iff u(x) \ge u(y)$ for all $x, y \in X$.

**Theorem (Debreu 1954).** Let $\succsim$ be a complete, transitive, continuous relation on a topological space $X$, and suppose that $X$ is second countable, or that $X$ is connected and separable. Then there is a continuous function $u\colon X \to \mathbb{R}$ that represents $\succsim$.

In the second-countable case the proof rests on Debreu's open-gap lemma, whose proof was completed in Debreu (1964): for every $T \subseteq \mathbb{R}$ there is a strictly increasing $g\colon T \to \mathbb{R}$ such that every gap of $g(T)$, meaning every maximal nondegenerate interval of $\mathbb{R} \setminus g(T)$ with points of $g(T)$ on both sides, is an open interval.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](represents.md)

## Proof depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](represents.md)
- [Existence of a utility representation](exists-represents.md)

## Expansion

- Existence of some representation: from a countable base (or a countable dense set in the connected case) extract a countable order-dense family and build $v\colon X \to \mathbb{R}$ with $x \succsim y \iff v(x) \ge v(y)$.
- Open-gap lemma: for $T \subseteq \mathbb{R}$ construct a strictly increasing $g$ on $T$ all of whose gaps are open, by collapsing the countably many closed or half-open gaps.
- Continuity: show that a representation whose image has only open gaps has open preimages of open rays, using closedness of the contour sets; in the connected separable case the image is an interval and this step is direct.

## Sources

- Gerard Debreu, "Representation of a preference ordering by a numerical function", in R. M. Thrall, C. H. Coombs, and R. L. Davis (eds.), *Decision Processes*, Wiley, 1954, pp. 159–165; reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 105–110, [doi:10.1017/ccol052123736x.007](https://doi.org/10.1017/ccol052123736x.007).
- Gerard Debreu, "Continuity Properties of Paretian Utility", *International Economic Review* 5(3):285–293, 1964, [doi:10.2307/2525513](https://doi.org/10.2307/2525513).
