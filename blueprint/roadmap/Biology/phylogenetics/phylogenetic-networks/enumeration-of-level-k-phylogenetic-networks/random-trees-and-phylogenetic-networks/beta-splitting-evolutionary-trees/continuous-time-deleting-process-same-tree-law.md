# Continuous-time deleting process: same tree law

This page concerns the Beta-splitting evolutionary model with extinction. It compares a continuous-time process that splits and freezes leaves with the discrete generating–organizing–deleting process. It asks whether the two give the same random tree when branch lengths are ignored.

Fix $\alpha, \beta > -1$. Let $B_1, B_2, \dots$ be i.i.d. $\mathrm{Beta}(\alpha + 1, \beta + 1)$ and $U_1, U_2, \dots$ i.i.d. uniform on $[0,1]$, independent of the $B_i$. Start with a single root labelled by the interval $[0,1]$, which records the diversification potential of the lineage. To split a leaf with interval $[a,b]$ at step $i$, make it internal node $i$ and split it into a left leaf $[a, a + (b-a)B_i]$ and a right leaf $[a + (b-a)B_i, b]$. The result is a ranked planar binary tree: left and right children are distinguished and internal nodes are labelled in the order of the splits.

Fix $\delta \in [0,1)$. Adding freezing (extinction) events with probability $\delta$ per event gives a generating–organizing–deleting process, called the discrete process below. Let $V_1, V_2, \dots$ and $D_1, D_2, \dots$ be i.i.d. uniform on $[0,1]$, independent of each other and of the $B_i$ and $U_i$. At step $i$, if $V_i < \delta$, the leaf whose interval contains $D_i$ is frozen; nothing changes if it is already frozen. Otherwise, the leaf whose interval contains $U_i$ is split as above if it is active (not frozen), and the event is cancelled if it is frozen. A frozen leaf can no longer split. An effective event is an event that affects an active leaf and so changes the tree.

Fix also a rate $\lambda > 0$. In the continuous-time version, $L_j$ is the interval length (potential) of the $j$-th active leaf. When a split occurs, the new internal node gets the label $N$, the first integer larger than all integer labels in the current tree. Its interval $[a,b]$ is split into $[a, a + B_N(b-a)]$ and $[a + B_N(b-a), b]$. The embedded tree is the discrete ranked planar tree that this process builds, without the times of the events.

**Lemma.** In the continuous-time version, each active leaf with potential $L_j$ splits at rate $\lambda(1-\delta)L_j$ and goes extinct at rate $\lambda\delta L_j$. Its embedded tree after $n$ events has the same law as the discrete process stopped after $n$ effective events.

## Sources

- Raazesh Sainudiin, Amandine Véber, "A Beta-splitting model for evolutionary trees", Royal Society Open Science 3 (2016), 160016, <https://doi.org/10.1098/rsos.160016>. Published version of arXiv:1511.08828, cited next; locators there refer to the arXiv version.
- Raazesh Sainudiin, Amandine Veber, "A Beta-splitting model for evolutionary trees", arXiv (2015). Lemma 2 (Section 5). <https://doi.org/10.48550/arXiv.1511.08828>
