# Gilboa–Schmeidler inductive inference and case-based ranking

Gilboa and Schmeidler show that rankings of eventualities that combine consistently across databases of past cases are represented by additive similarity-weighted sums over the cases in memory.

**Setting.** $X$ is a set of eventualities with $|X|\ge4$ and $C$ a set of case types. A database is $I:C\to\mathbb{Z}_+$ with finite support, and databases add pointwise. For each database $I$ there is a binary relation $\succsim_I$ on $X$. Axioms: order (each $\succsim_I$ is complete and transitive); combination (if $x\succsim_Iy$ and $x\succsim_Jy$ then $x\succsim_{I+J}y$, strictly if either is strict); Archimedean (if $x\succ_Jy$ then for every $I$ there is $k\in\mathbb{N}$ with $x\succ_{I+kJ}y$); diversity (for distinct $x,y,z,w$ some $I$ has $x\succ_Iy\succ_Iz\succ_Iw$).

**Theorem (Gilboa and Schmeidler 2003).** The axioms hold if and only if there is $v:X\times C\to\mathbb{R}$ such that for all $I$ and $x,y$

$$
x\succsim_Iy\iff\sum_{c\in C}I(c)\,v(x,c)\ge\sum_{c\in C}I(c)\,v(y,c),
$$

and the matrix $v$ is diverse on the database domain: for every ordered quadruple of distinct $x,y,z,w$ there is a finitely supported nonnegative integer weight vector whose resulting row scores are strictly ordered as $x,y,z,w$. Linear independence over arbitrary signed weights is not sufficient. Such $v$ is unique up to $v'=\alpha v+\beta$ with $\alpha>0$ and $\beta:C\to\mathbb{R}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Combination and Archimedean axioms extend each $\succsim_I$ consistently to rational-valued databases, making $\{I:x\succsim_Iy\}$ a convex cone.
- Separating hyperplanes give, for each pair, a linear functional representing the comparison.
- Diversity aligns the functionals across pairs, yielding a common $v$ and the uniqueness statement.

## Sources

- [Inductive Inference: An Axiomatic Approach](https://doi.org/10.1111/1468-0262.00388) — Gilboa, I. and Schmeidler, D. (2003), Econometrica 71, 1–26.
