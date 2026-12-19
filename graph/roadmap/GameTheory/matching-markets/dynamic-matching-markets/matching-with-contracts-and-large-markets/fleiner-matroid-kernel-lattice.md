# Fleiner fixed-point stable matchings

Stable pairs defined by two substitutable choice functions on a common ground set exist and form a complete lattice by Tarski's theorem; matroid kernels arise as a special case.

**Setting.** Let $E$ be a finite set and $C_1,C_2:2^E\to2^E$ choice functions with $C_i(A)\subseteq A$, and $R_i(A)=A\setminus C_i(A)$. The function $C_i$ is substitutable if $A\subseteq B$ implies $A\cap C_i(B)\subseteq C_i(A)$, equivalently $R_i(A)\subseteq R_i(B)$; it is increasing if $A\subseteq B$ implies $|C_i(A)|\le|C_i(B)|$.

**Definition (Stable pair).** A pair $(A,B)$ of subsets of $E$ is stable if $A\cup B=E$ and $C_1(A)=C_2(B)=A\cap B$; then $A\cap B$ is a stable set. Equivalently, $(A,B)$ is a fixed point of

$$
F(A,B)=\big(E\setminus R_2(B),\,E\setminus R_1(A)\big).
$$

**Theorem (Fleiner 2003).** (i) If $C_1$ and $C_2$ are substitutable, $F$ is monotone for the order with $(A,B)\preceq(A',B')$ iff $A\subseteq A'$ and $B\supseteq B'$, so the stable pairs form a nonempty complete lattice. (ii) If moreover $C_1$ and $C_2$ are increasing, all stable sets have the same cardinality. (iii) For matroids $M_1,M_2$ on $E$ with linear orders, let $C_i(A)$ be the greedy optimal basis of $A$ in $M_i$; these functions are substitutable and increasing, so the stable sets, which are the matroid kernels, exist and carry the lattice structure of (i).

## Expansion

- Check that substitutability makes $F$ order preserving and apply Tarski's theorem on the finite lattice $2^E\times2^E$.
- Verify that fixed points of $F$ are exactly the stable pairs.
- With increasing choice functions, compare least and greatest fixed points to obtain equal stable-set sizes.
- Show greedy matroid choice is substitutable and increasing and that its stable sets coincide with matroid kernels.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Fleiner, A Fixed-Point Approach to Stable Matchings and Some Applications, Mathematics of Operations Research 28 (2003), 103-126](https://doi.org/10.1287/moor.28.1.103.14256)
- Related record (later paper by the same author): [Fleiner, On Stable Matchings and Flows, Algorithms (2014)](https://doi.org/10.3390/a7010001)
