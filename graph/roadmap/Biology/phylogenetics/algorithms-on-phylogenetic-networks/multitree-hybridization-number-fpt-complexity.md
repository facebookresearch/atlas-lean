# Fixed-parameter complexity of hybridization number for four or more trees

Hybridization Number on two rooted binary trees can be solved in time $O(3.18^k\,\mathrm{poly}(n))$ and on three trees in time $c^k\,\mathrm{poly}(n)$; van Iersel, Kelk, Lekić, Whidden and Zeh ask whether there exists an algorithm with running time $c^k\,\mathrm{poly}(n)$ for four or more trees.

**Problem.** Let $X$ be a set of $n$ taxa. A rooted phylogenetic network on $X$ is a rooted acyclic digraph whose leaves are bijectively labeled by $X$; its hybridization number is the sum of all in-degrees minus the number of vertices plus one. Given rooted binary phylogenetic trees $T_1,\dots,T_m$ on $X$ and an integer $k$, the Hybridization Number problem asks whether some network has hybridization number at most $k$ and contains an embedding of each $T_i$. An algorithm is EPT (in $k$) if it runs in time $O(c^k\,\mathrm{poly}(n))$ for a constant $c$.

**Question.** For $m\ge 4$ input trees, is there an EPT algorithm for Hybridization Number, that is, one running in time $O(c^k\,\mathrm{poly}(n))$?

## What would settle it

An algorithm for Hybridization Number on $m\ge 4$ rooted binary trees with running time $O(c^k\,\mathrm{poly}(n))$, for a constant $c$ (possibly depending on $m$), for instance by extending the source's mapping from network vertices to tree vertices beyond three trees; or a lower bound, under a standard hypothesis such as the Exponential Time Hypothesis, ruling out such running times for some fixed $m$.

## Status

Status (as of 2026-12-12): Open problem as posed by van Iersel, Kelk, Lekić, Whidden and Zeh (2016, abstract and Section 1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The published abstract states that the techniques "generalize to more than three input trees with the exception of one key lemma that maps nodes in the network to tree nodes", and that "the main open problem therefore is to prove results that establish such a mapping for more than three trees"; Section 1 of the arXiv version lists extending the result "to four or more trees" and, as a separate challenge about optimizing the constant $c$ of its three-tree algorithm, asks "How close can we get to the competitive $O(3.18^k\cdot\mathrm{poly}(n))$ running time achieved in the case of two trees?" The two-tree running time is due to Whidden, Beiko and Zeh via maximum acyclic agreement forests. For any number of trees the problem is fixed-parameter tractable through the quadratic kernel of van Iersel and Linz, but with a running time that is not single-exponential in $k$. A fixed-parameter algorithm for two not necessarily binary trees is [the terminal-based algorithm](../phylogenetic-networks/terminals-and-the-nonbinary-hybridization-number/terminal-based-fpt-algorithm-for-the-hybridization-number.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: "an EPT algorithm exists" quantifies over algorithms and over a constant possibly depending on $m$, so a formal version must first fix the decision problem, the running-time model and the dependence on $m$. Planned pages: (1) rooted binary phylogenetic trees, rooted phylogenetic networks, display, and the hybridization number of a network and of a tree collection; (2) the decision problem Hybridization Number on $m$ trees; (3) for each fixed $m\ge 4$ (starting with $m=4$), the proposition that some algorithm decides it in time at most $c^k\,p(n)$ for a constant $c$ and a polynomial $p$; (4) optionally, the uniform version with $c$ independent of $m$.

## Sources

- L. van Iersel, S. Kelk, N. Lekić, C. Whidden, N. Zeh, "Hybridization number on three rooted binary trees is EPT", *SIAM Journal on Discrete Mathematics* 30(3) (2016), 1607–1631. <https://doi.org/10.1137/15M1036579>; Section 1 of arXiv:1402.2136v3. <https://arxiv.org/abs/1402.2136v3>
- C. Whidden, R. G. Beiko, N. Zeh, "Fixed-parameter algorithms for maximum agreement forests", *SIAM Journal on Computing* 42(4) (2013), 1431–1466. <https://doi.org/10.1137/110845045>
- L. van Iersel, S. Linz, "A quadratic kernel for computing the hybridization number of multiple trees", *Information Processing Letters* 113(9) (2013), 318–323. <https://doi.org/10.1016/j.ipl.2013.02.010>
