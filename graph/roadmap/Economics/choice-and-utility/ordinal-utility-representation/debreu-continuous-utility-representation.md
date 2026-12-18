# Debreu's continuous utility representation theorem

A continuous complete preorder on a second-countable space, or on a connected separable space, has a continuous real-valued utility representation.

**Setting.** Let $X$ be a topological space and $\succsim$ a binary relation on $X$ that is complete ($x \succsim y$ or $y \succsim x$ for all $x, y \in X$) and transitive. The relation $\succsim$ is *continuous* if for every $x \in X$ the upper contour set $\{y \in X : y \succsim x\}$ and the lower contour set $\{y \in X : x \succsim y\}$ are closed in $X$. A function $u\colon X \to \mathbb{R}$ *represents* $\succsim$ if $x \succsim y \iff u(x) \ge u(y)$ for all $x, y \in X$.

**Theorem (Debreu 1954).** Let $\succsim$ be a complete, transitive, continuous relation on a topological space $X$, and suppose that $X$ is second countable, or that $X$ is connected and separable. Then there is a continuous function $u\colon X \to \mathbb{R}$ that represents $\succsim$.

## Depends on

- [Rational preference relation](../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](represents.md)

## Expansion

- Existence of some representation: a complete, transitive relation has a representation if some countable set $Z$ is order dense, meaning that whenever $x \succ y$ and neither $x$ nor $y$ is indifferent to an element of $Z$, some $z \in Z$ has $x \succ z \succ y$ (Fishburn 1970, Definition 3.1 and Theorem 3.1, p. 27). Under continuity the sets $\{w : w \succ y\}$ and $\{w : x \succ w\}$ are open. With a countable base, let $D$ contain one point of each nonempty basic open set, and call $x \succ y$ a jump if no $w$ has $x \succ w \succ y$. For a jump, $\{w : w \succ y\} = \{w : w \succsim x\}$ is open and contains a basic open set $B_x \ni x$ with $B_x \subseteq \{w : w \succsim x\}$; upper elements $x, x'$ with $B_x = B_{x'}$ are indifferent, so up to indifference there are countably many upper elements of jumps, and adding one of each to $D$ gives an order-dense countable $Z$, because when $x \succ y$ is not a jump the nonempty open set $\{w : x \succ w \succ y\}$ meets $D$. In the connected separable case there are no jumps, since $\{w : w \succ y\} = \{w : w \succsim x\}$ would be a nonempty proper subset that is both open and closed, and a countable dense set meets every nonempty open set $\{w : x \succ w \succ y\}$.
- Open-gap lemma (Debreu 1964, Section 1, p. 285, as stated and used in Fishburn 1970, proof of Theorem 3.5, pp. 36–37): for every $T \subseteq \mathbb{R}$ there is a strictly increasing $g\colon T \to \mathbb{R}$ such that every gap of $g(T)$, meaning every maximal nondegenerate interval of $\mathbb{R} \setminus g(T)$ with points of $g(T)$ on both sides, is an open interval; construct it by collapsing the countably many closed or half-open gaps.
- Continuity: show that a representation whose image has only open gaps has open preimages of open rays, using closedness of the contour sets (Fishburn 1970, Theorem 3.5 and its proof, pp. 36–37); in the connected separable case, after opening the gaps, the image is an interval and this step is direct.

## Sources

- Gerard Debreu, *Representation of a preference ordering by a numerical function*, in R. M. Thrall, C. H. Coombs, and R. L. Davis (eds.), *Decision Processes*, Wiley, 1954, pp. 159–165; reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 105–110, [doi:10.1017/ccol052123736x.007](https://doi.org/10.1017/ccol052123736x.007), Theorem II (continuous utility representations of continuous complete preorders) (not read; unverified).
- Gerard Debreu, *Continuity Properties of Paretian Utility*, *International Economic Review* 5(3):285–293, 1964, [doi:10.2307/2525513](https://doi.org/10.2307/2525513), Section 1, the open-gap theorem, p. 285, and its Corollary, pp. 289–290 (the open-gap lemma used in the second-countable case); Section 3, Propositions 3–4, p. 291 (not read; unverified).
- Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley, 1970, [DTIC AD0708563](https://apps.dtic.mil/sti/pdfs/AD0708563.pdf), Section 3.1 (Definition 3.1, order denseness, and Theorem 3.1, p. 27: a weak order has a real-valued representation if and only if a countable subset of the indifference classes is order dense) and Section 3.4 (Definition 3.3 and Theorem 3.5, pp. 35–37: a weak order with a representation has a continuous one if and only if its strict upper and lower contour sets are open, proved through Debreu's open-gap theorem of 1964, p. 285).
