# Fleiner fixed-point stable matchings

Stable pairs defined by two substitutable choice functions on a common ground set exist and form a complete lattice by Tarski's theorem; matroid kernels arise as a special case.

**Setting.** Let $E$ be a finite set and $C_1,C_2:2^E\to2^E$ choice functions with $C_i(A)\subseteq A$, and $R_i(A)=A\setminus C_i(A)$. The function $C_i$ is substitutable if $A\subseteq B$ implies $A\cap C_i(B)\subseteq C_i(A)$, equivalently $R_i(A)\subseteq R_i(B)$; it is increasing if $A\subseteq B$ implies $|C_i(A)|\le|C_i(B)|$.

**Definition (Stable pair).** A pair $(A,B)$ of subsets of $E$ is stable if $A\cup B=E$ and $C_1(A)=C_2(B)=A\cap B$; then $A\cap B$ is a stable set. Equivalently, $(A,B)$ is a fixed point of

$$
F(A,B)=\big(E\setminus R_2(B),\,E\setminus R_1(A)\big).
$$

**Theorem (Fleiner 2003).** (i) If $C_1$ and $C_2$ are substitutable, $F$ is monotone for the order with $(A,B)\preceq(A',B')$ iff $A\subseteq A'$ and $B\supseteq B'$, so the stable pairs form a nonempty complete lattice. (ii) If moreover $C_1$ and $C_2$ are increasing, all stable sets have the same cardinality. (iii) For matroids $M_1,M_2$ on $E$ with linear orders, let $C_i(A)$ be the greedy optimal basis of $A$ in $M_i$; these functions are substitutable and increasing, so the stable sets, which are the matroid kernels, exist. The lattice in (i) consists of stable pairs, and different pairs can have the same stable set. Under the assumptions of (ii), and so for matroid kernels, the stable sets themselves form a lattice too: with $S\le T$ if and only if $C_1(S\cup T)=T$, the join of $S$ and $T$ is $C_1(S\cup T)$ and their meet is $C_2(S\cup T)$.

## Expansion

- Check that substitutability makes $F$ order preserving and apply Tarski's theorem on the finite lattice $2^E\times2^E$.
- Verify that fixed points of $F$ are exactly the stable pairs.
- With increasing choice functions, compare least and greatest fixed points to obtain equal stable-set sizes.
- Show greedy matroid choice is substitutable and increasing and that its stable sets coincide with matroid kernels.
- For the lattice of stable sets let $(A_1,B_1)$ and $(A_2,B_2)$ be stable pairs with stable sets $S_i=A_i\cap B_i$, and put $A=A_1\cup A_2$ and $B=B_1\cap B_2$. Substitutability gives $C_1(A)\subseteq A\cap B\subseteq C_2(B)$. Since $C_1$ and $C_2$ are increasing, $|C_1(A)|$ is at least and $|C_2(B)|$ at most the common size of the stable sets. So the three sets are equal and $(A,B)$ is stable. Every element of $A\cap B$ lies in $S_1$ or in $S_2$, and substitutable increasing choice functions do not change their choice when rejected elements are removed, so $A\cap B=C_1(S_1\cup S_2)$. In the same way the pair $(A_1\cap A_2,B_1\cup B_2)$ is stable with stable set $C_2(S_1\cup S_2)$. Both stable sets depend only on $S_1$ and $S_2$, not on the pairs, so the lattice operations on pairs pass to the stable sets.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Fleiner, A Fixed-Point Approach to Stable Matchings and Some Applications, Mathematics of Operations Research 28 (2003), 103-126](https://doi.org/10.1287/moor.28.1.103.14256)
- Related record (later paper by the same author): [Fleiner, On Stable Matchings and Flows, Algorithms (2014)](https://doi.org/10.3390/a7010001)
