# Episode support of a disease concept

Fix one observation window, a finite set $E$ of eligible episodes, a finite set $C$ of concepts and a single vocabulary release. Let $(C,H)$ be a DAG (directed acyclic graph) of validated parent-to-child inclusions. A path $c\leadsto d$ may have length zero. Given the set $J\subseteq E\times C$ of direct positive annotations, the **episode support** and reported count of $c\in C$ are

$$
S_J(c)=\{e\in E:\exists d\in C,\ (e,d)\in J\ \text{and}\ c\leadsto d\},\qquad N_J(c)=|S_J(c)|.
$$

## Why use a set?

An episode belongs once even when two labels normalize to the same concept or several paths lead to the root. A direct annotation also counts for its own concept. The count describes recorded evidence, not all disease present in the population.

## Work it out

Let $R$ parent $A,B$ and let both parent $X$. With one episode directly annotated at $X$, there are two paths from $R$ to $X$ but only one witness episode in $S_J(R)$. What if an episode is annotated only at $R$? Its root membership has a zero-length path; it need not belong to either child's support. Thus child coverage, not merely the existence of a root, is needed to reconstruct the root from the children.

## Expansion

**Monotonicity of support** (a derived consequence, which the linked declaration does not state). Removing a positive annotation can only remove witnesses: if $J'\subseteq J$, then $S_{J'}(c)\subseteq S_J(c)$, and so $N_{J'}(c)\le N_J(c)$ since $E$ is finite. This presumes that the remaining annotations, concept meanings, hierarchy and eligible episodes are unchanged.

Statement prerequisites:

- [Binary relation as a set of ordered pairs](../../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)

## Sources

- Peng, Jiang and Radivojac, [*Enumerating consistent sub-graphs of directed acyclic graphs*, §§3.1–3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC6022688/): the parent-to-child orientation and inheritance of annotations to ancestors. Here the counted objects are episodes, not the consistent subgraphs counted in that paper.
- Lehman, Leighton and Meyer, [*Mathematics for Computer Science*, Fall 2010, §11.8](https://ocw.mit.edu/courses/6-042j-mathematics-for-computer-science-fall-2010/fd14182dfb1a679eda5cbd38c48c8bb5_MIT6_042JF10_chap11.pdf): cardinality of unions of finite sets.
