# Psychological and behavioral attitudes toward information

In [an agent with psychological preferences](agent-with-psychological-preferences.md):

1. the agent is psychologically information-loving (respectively -averse, -neutral) if and only if $u(a, \cdot)$ is convex (respectively concave, affine) on $\Delta \Theta$ for every $a \in A$, and he is behaviorally information-loving (respectively -averse, -neutral) if and only if $U$ is convex (respectively concave, affine);
2. if the agent is psychologically information-loving, he is behaviorally information-loving; and if $A$ is a convex subset of $\mathbb{R}^k$ and $u$ is jointly concave on $A \times \Delta \Theta$, he is behaviorally information-averse.

## Proof sketch

Part 2 follows from part 1 and two facts about $U = \max_a u(a, \cdot)$. A pointwise maximum of convex functions is convex. If $A$ is convex and $u$ is jointly concave, then for $\nu = \lambda \nu_1 + (1 - \lambda)\nu_2$ and maximizers $a_1, a_2$ at $\nu_1, \nu_2$, the action $\lambda a_1 + (1 - \lambda) a_2 \in A$ gives

$$
U(\nu) \ge u(\lambda a_1 + (1 - \lambda) a_2, \nu) \ge \lambda U(\nu_1) + (1 - \lambda) U(\nu_2),
$$

so $U$ is concave.

Part 1 follows from [convexity on beliefs through the Blackwell order](convexity-on-beliefs-through-the-blackwell-order.md), applied to $\pm u(a, \cdot)$ for each $a$ and to $\pm U$, whose equivalence of items 3 and 4 is exactly part 1. The direction from information-loving to convex is proved there; the direction from convex to information-loving uses its step from 4 to 1.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [Convexity on beliefs through the Blackwell order](convexity-on-beliefs-through-the-blackwell-order.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Section II, Proposition 1, with its proof in the Appendix, which uses Lemma 3 of the Appendix (the characterization of convex functions by the Blackwell order) for part 1. For the second statement of part 2 the source argues through continuity of $u$ and the convex maximum theorem; this page gives a direct argument. Read in the published version.
