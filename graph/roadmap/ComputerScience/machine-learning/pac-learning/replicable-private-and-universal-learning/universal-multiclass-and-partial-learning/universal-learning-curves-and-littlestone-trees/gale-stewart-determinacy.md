# The learning game is determined, and the adversary wins exactly on an infinite Littlestone tree

Let $H \subseteq \{0,1\}^X$ and let $\mathfrak{G}$ be the learning Gale–Stewart game of $H$. Then:

1. exactly one of the two players has a winning strategy in $\mathfrak{G}$;
2. the adversary $P_A$ has a winning strategy if and only if $H$ has an infinite Littlestone tree, so the learner $P_L$ has one if and only if $H$ has no infinite Littlestone tree;
3. if $X$ is a Polish space and $H$ is measurable (there are a Polish space $\Theta$ and a Borel map $h : \Theta \times X \to \{0,1\}$ with $H = \{h(\theta, \cdot) : \theta \in \Theta\}$), then the winning player has a universally measurable winning strategy; in particular, when $H$ has no infinite Littlestone tree, $P_L$ has one.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, R. van Handel, A. Yehudayoff, "A Theory of Universal Learning", STOC (2021), arXiv:2011.04483, Theorem A.1, Lemma 3.2, Definition 3.3 and Corollary 3.5 (with Theorem B.1).
