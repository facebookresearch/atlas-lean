# Paradoxical decomposition of a group action

A group action $G \curvearrowright X$ on a nonempty set $X$ is paradoxical if $X$ contains pairwise disjoint subsets $A_1, \dots, A_m, B_1, \dots, B_n$ and elements $g_1, \dots, g_m, h_1, \dots, h_n \in G$ such that $\bigcup_i g_i A_i = X = \bigcup_j h_j B_j$; a group $G$ is paradoxical if its left-translation action on itself is paradoxical.

**Definition (Paradoxical action and paradoxical group).** Let a group $G$ act on a **nonempty** set $X$.

1. The action $G \curvearrowright X$ is **paradoxical** (or $X$ is **$G$-paradoxical**) if there exist finite integers $m, n \ge 1$, pairwise disjoint subsets $A_1, \dots, A_m, B_1, \dots, B_n \subseteq X$, and group elements $g_1, \dots, g_m, h_1, \dots, h_n \in G$ such that

    $$
    X = \bigcup_{i=1}^{m} g_i A_i = \bigcup_{j=1}^{n} h_j B_j.
    $$

    (Equivalently, by trimming overlaps, one may require the pieces $A_1, \dots, A_m, B_1, \dots, B_n$ to partition $X$ and the translates within each covering union to be pairwise disjoint.)

2. A group $G$ is **paradoxical** if its left-translation action on $X = G$ is paradoxical.

**Canonical example ($F_2$ is paradoxical).** For $F_2 = \langle a, b \rangle$, write $W(x)$ for the set of reduced words beginning with the letter $x \in \{a, a^{-1}, b, b^{-1}\}$, and let $P = \{a^{-k} : k \ge 0\}$. Setting $A_1 = W(a) \cup P$, $A_2 = W(a^{-1}) \setminus P$, $B_1 = W(b)$, and $B_2 = W(b^{-1})$ gives a partition of $F_2$ (including the identity $1 \in P$) into four pairwise disjoint pieces satisfying $A_1 \cup a A_2 = F_2$ and $B_1 \cup b B_2 = F_2$.

## Depends on

- [Group action](../../../permutation-groups/group-actions/group-action.md)
- [Free group](../../../free-groups/free-group.md)
- [Reduced-word normal form of an element of a free group](../../../free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Proof depends on

None.

## Sources

- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press, 1993, [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 1 (Definition 1.1 and Theorem 1.2).
- Tullio Ceccherini-Silberstein and Michel Coornaert, *Cellular Automata and Groups*, Springer Monographs in Mathematics, Springer, 2010, [DOI 10.1007/978-3-642-14034-1](https://doi.org/10.1007/978-3-642-14034-1), Chapter 4, Section 4.8.
