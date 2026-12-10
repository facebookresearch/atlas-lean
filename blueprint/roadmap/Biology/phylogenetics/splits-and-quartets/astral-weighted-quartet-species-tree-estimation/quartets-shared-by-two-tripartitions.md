# Quartets shared by two tripartitions

This page counts the quartet trees that two internal nodes of unrooted binary trees on the same leaf set both induce, with the same two leaves grouped together at both nodes. It expresses this count through the sizes of the intersections of the parts of the two nodes.

Every internal node of an unrooted binary tree on a leaf set $L$ splits $L$ into three nonempty parts, a **tripartition** $A_1 \mid A_2 \mid A_3$; conversely the tripartitions determine the internal nodes. For distinct leaves $a, b, c, d$, $ab|cd$ denotes the unrooted quartet tree on $\{a, b, c, d\}$ that separates $\{a, b\}$ from $\{c, d\}$. A tripartition **induces $ab|cd$ at the pair $\{a, b\}$** if $a$ and $b$ lie in one part and $c$ and $d$ lie in the other two parts, one in each; every tree containing that node then induces the unrooted quartet tree $ab|cd$. A tripartition that induces $ab|cd$ at $\{a, b\}$ separates $c$ from $d$, so it does not induce $ab|cd$ at $\{c, d\}$.

**Proposition** (Eq. 1). Let $T = A_1 \mid A_2 \mid A_3$ be a tripartition of $L$ with parts $A_1, A_2, A_3$, let $T' = B_1 \mid B_2 \mid B_3$ be a tripartition of $L$ with parts $B_1, B_2, B_3$, and let $C_{ij} = |A_i \cap B_j|$, the number of leaves lying in both $A_i$ and $B_j$, for $i, j \in \{1, 2, 3\}$. The number of quartet trees that $T$ and $T'$ both induce *at the same pair* (the same two leaves grouped in one part of $T$ and in one part of $T'$) is

$$QI(T, T') = \sum_{(a, b, c) \in \mathfrak S_3} F(C_{1a}, C_{2b}, C_{3c}),$$

$$F(a, b, c) = \binom{a}{2} b c + a \binom{b}{2} c + a b \binom{c}{2} = \frac{a b c\,(a + b + c - 3)}{2},$$

where $\mathfrak S_3$ is the set of permutations of $\{1, 2, 3\}$, each written as the triple $(a, b, c)$ of the images of $1, 2, 3$, so that $C_{1a} = |A_1 \cap B_a|$, $C_{2b} = |A_2 \cap B_b|$ and $C_{3c} = |A_3 \cap B_c|$; in the formula for $F$, the letters $a, b, c$ stand for nonnegative integers.

## Depends on

None.

## Proof depends on

None.

## Expansion

A quartet tree induced by both nodes at the same pair $\{a, b\}$ determines a matching of the parts of $T$ with the parts of $T'$, namely the one matching the part containing $a, b$ in $T$ with that in $T'$ and the parts containing $c$ and $d$ likewise; it takes $a, b$ from one matched intersection and one leaf from each of the other two. Summing over the six matchings counts each such quartet tree once. Grouping only by the unrooted topology would not do: $ab|c|d$ and $a|b|cd$ both lie on trees inducing $ab|cd$, yet every intersection of their parts has at most one element, so $QI = 0$. The closed form of $F$ follows from $\binom{a}{2} = a(a-1)/2$.

## Sources

- S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and thousands of genes*, Bioinformatics (2015). <https://doi.org/10.1093/bioinformatics/btv234> (PMCID: PMC4765870), Section 2 (Background: ASTRAL-I), Equation (1) and the formula for $F$ following it.
