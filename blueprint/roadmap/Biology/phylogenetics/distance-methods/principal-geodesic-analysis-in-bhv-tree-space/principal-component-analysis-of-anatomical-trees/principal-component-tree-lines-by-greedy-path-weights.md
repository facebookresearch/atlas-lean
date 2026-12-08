# Principal component tree-lines are maximum-weight paths in the support tree

**Setting.** Rooted binary trees (for example the branching topology of an individual's brain arteries) are placed in correspondence so that each tree $t$ is a set of nodes of a common labeled binary tree containing the root, closed under taking parents. For a data set $T = \{t_1, \dots, t_n\}$, the *support tree* is $\mathrm{Supp}(T) = \bigcup_i t_i$, and the distance between trees is the size of the symmetric difference,

$$
d(t_1, t_2) = |t_1 \setminus t_2| + |t_2 \setminus t_1|.
$$

Fix a starting tree $\ell_0$ contained in every $t_i$, that is $\ell_0 \subseteq \operatorname{Int}(T) = \bigcap_i t_i$, the *intersection tree* (the source's applications take $\ell_0 = \operatorname{Int}(T)$). A **tree-line** $L = \{\ell_0, \dots, \ell_m\}$ starting at $\ell_0$ is a sequence of trees in which $\ell_i$ is obtained from $\ell_{i-1}$ by adding one node $v_i$, each $v_{i+1}$ being a child of $v_i$; its *path* is $V_L = \ell_m \setminus \ell_0$. The projection of a tree $t$ onto $L$ is $P_L(t) = \arg\min_{\ell \in L} d(t, \ell)$, and onto a union of tree-lines with a common start it is the closest member of $\{\ell_{1,i_1} \cup \dots \cup \ell_{q,i_q}\}$. The **$k$-th principal component tree-line** is, among tree-lines starting at $\ell_0$,

$$
L_k^* = \arg\min_{L \text{ starting at } \ell_0} \sum_{t_i \in T} d\big(t_i,\, P_{L_1^* \cup \dots \cup L_{k-1}^* \cup L}(t_i)\big).
$$

**Theorem.** Let $k \ge 1$ and $L_1^*, \dots, L_{k-1}^*$ be the first $k-1$ principal component tree-lines. For $v \in \mathrm{Supp}(T)$ put

$$
w_k(v) = \begin{cases} 0, & v \in V_{L_1^*} \cup \dots \cup V_{L_{k-1}^*},\\ \#\{i : v \in t_i\}, & \text{otherwise.} \end{cases}
$$

Then $L_k^*$ is the tree-line starting at $\ell_0$ whose path maximizes $\sum_{v \in V_L} w_k(v)$ over tree-lines $L$ starting at $\ell_0$ with paths in the support tree (the source's Theorem 2.1, via Claim 3.3 for starting tree $\ell_0$). Consequently the principal component tree-lines can be computed in linear time (the source's Section 1).

## Expansion

Two projection identities drive the proof (the source's Section 3, Claims 3.1–3.3). For one tree-line, $P_L(t) = \ell_0 \cup (t \cap V_L)$: walking down the line adds a node that lies in $t$ (reducing the distance by one) or not (increasing it by one), and the best stopping point keeps exactly the initial run of path nodes contained in $t$, which, by closure of $t$ under parents, is $t \cap V_L$. For tree-lines with a common start, the projection onto their union is the union of the individual projections. Hence minimizing the total residual distance is equivalent to maximizing $\sum_i |(V_L \cup S) \cap t_i|$ with $S$ the nodes already covered by earlier components, and every new path node contributes its data multiplicity unless it is already in $S$, which is exactly the weight $w_k$.

## Remarks

**The source's claims beyond the statement above.**

> Note that most of the lines slope downwards, suggesting that older people tend to have a smaller *PC1* projection than younger people. Statistical significance of this downward slope is tested by calculating the standard linear regression *p*-value for the null hypothesis of 0 slope. For the left tree, using the descendant correspondence, the *p*-value is 0.0025. This result is strongly significant, indicating that this component is connected with age. This is consistent with the results of Bullitt et al (2008), who noted a decreasing trend with age in the total number of nodes. Our result is the first location specific version of this.

— B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, arXiv:0810.0944v2, Section 2.3, "Real Data Results", p. 14.

> The data analyzed here are from a study of Magnetic Resonance Angiography brain images of a set of 73 human subjects of both sexes, ranging in age from 18 to 72, which can be found at Handle (2008).

— ibid., Section 2, "Data and Analysis".

## Sources

- B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, "A principal component analysis for trees", *Ann. Appl. Stat.* 3(4) (2009), 1597–1615, <https://doi.org/10.1214/09-AOAS263>.
- B. Aydın, G. Pataki, H. Wang, E. Bullitt and J. S. Marron, *A principal component analysis for trees*, preprint arXiv:0810.0944v2, Section 2.2 (Definitions 2.1–2.9, Theorem 2.1), Section 2.3 and Section 3 (Claims 3.1–3.3); the locators on this page follow its numbering. <https://doi.org/10.48550/arXiv.0810.0944>
