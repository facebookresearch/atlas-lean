# The method of posterior covers

In [an agent with psychological preferences](agent-with-psychological-preferences.md), given $f : \Delta \Theta \to \mathbb{R}$, an *$f$-cover* is a finite family $\mathcal C$ of closed convex subsets of $\Delta \Theta$ such that the restriction of $f$ to each $C \in \mathcal C$ is convex. Its set of *outer points* is

$$
\operatorname{out}(\mathcal C) = \{\nu \in \Delta \Theta : \nu \text{ is an extreme point of } C \text{ whenever } \nu \in C \in \mathcal C\}.
$$

Then:

1. (*optimal support*) if $\mathcal C$ is a $U$-cover, then $p(\operatorname{out}(\mathcal C)) = 1$ for some optimal policy $p$;
2. (*reduction to primitives*) if $\mathcal C$ is a $u(a, \cdot)$-cover for every $a \in A$, then it is a $U$-cover; in particular, if $u(a, \theta, \nu) = u_C(a, \theta) + u_P(\nu)$ for some $u_C$ and $u_P$, then every $u_P$-cover is a $U$-cover;
3. (*concrete derivation*) if $f$ is the pointwise minimum of finitely many continuous affine functions $f_i$, $i \in I$, and $\varphi : \mathbb{R} \to \mathbb{R}$ is convex, then $\{\{\nu : f(\nu) = f_i(\nu)\} : i \in I\}$ is a $(\varphi \circ f)$-cover.

## Proof sketch

For part 2, on each $C \in \mathcal C$ the function $U = \max_a u(a, \cdot)$ is a pointwise maximum of convex functions, hence convex. In the separable case, $U = u_P + U_C$ with $U_C(\nu) = \max_a \int u_C(a, \theta)\, d\nu(\theta)$ a maximum of affine functions, so a $u_P$-cover is a $U$-cover because adding a convex function preserves convexity on each member. For part 3,

$$
\{\nu : f(\nu) = f_i(\nu)\} = \bigcap_{j \in I} \{\nu : f_i(\nu) \le f_j(\nu)\}
$$

is an intersection of closed half-spaces of $\Delta \Theta$, hence closed and convex; on it $f = f_i$ is affine, so $\varphi \circ f$ is convex there.

Part 1 needs (i) the existence of an optimal policy that is maximal for the Blackwell order, from compactness of $\mathcal R(\mu)$ and continuity of $\succeq_B$ (the source's proof of Theorem 1, first part); (ii) for each closed convex $C \subseteq \Delta \Theta$, a measurable map assigning to each $\nu \in C$ a probability measure on the extreme points of $C$ with barycenter $\nu$ (R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics 1757, Springer, 2001, Theorem 11.4); (iii) Jensen's inequality for convex functions on $C$ and probability measures on $C$ with a given barycenter; and (iv) Borel measurability of the extreme points of $C$.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

None.

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section III, Definition 3 and Theorem 1 with footnote 13, with the proof of Theorem 1 in the Appendix. This page assumes the affine functions in part 3 continuous, as the proof uses. Read in the published version.
