# Luce–Tukey additive conjoint measurement

Luce and Tukey showed that an ordering of pairs that satisfies cancellation, solvability and an Archimedean condition can be measured on interval scales that add up across the two factors.

**Setting.** Let $A$ and $P$ be nonempty sets and $\succsim$ a complete preorder on $A \times P$. Assume:

- independence: $(a,p) \succsim (b,p)$ for one $p$ implies it for all $p$, and symmetrically in the second factor;
- double cancellation: $(a,x) \succsim (b,y)$ and $(b,z) \succsim (c,x)$ imply $(a,z) \succsim (c,y)$;
- unrestricted solvability: for all $a,b \in A$ and $p \in P$ there is $q \in P$ with $(a,p) \sim (b,q)$, and for all $a \in A$ and $p,q \in P$ there is $b \in A$ with $(a,p) \sim (b,q)$;
- Archimedean condition: every strictly bounded standard sequence is finite;
- nontriviality: each factor has two elements that are strictly ranked.

**Theorem (Luce and Tukey 1964).** There are $\phi \colon A \to \mathbb{R}$ and $\psi \colon P \to \mathbb{R}$ with

$$
(a,p) \succsim (b,q) \iff \phi(a) + \psi(p) \ge \phi(b) + \psi(q).
$$

If $(\phi', \psi')$ is another such pair, then $\phi' = \lambda\phi + \beta$ and $\psi' = \lambda\psi + \gamma$ for some $\lambda > 0$ and real $\beta, \gamma$.

**Remarks.** A standard sequence in $A$ is a sequence $a_i$ with $(a_{i+1}, p) \sim (a_i, q)$ for fixed $p,q$ with $(a,p) \succ (a,q)$; it is strictly bounded if some $b,c \in A$ satisfy $(b,p) \succ (a_i,p) \succ (c,p)$ for all $i$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use solvability to build standard sequences, which act as a common unit of measurement on $A$.
- Double cancellation makes concatenating standard sequences associative and commutative, giving an Archimedean ordered semigroup.
- Hölder's theorem embeds that semigroup in the reals, which defines $\phi$; $\psi$ is then fixed by solvability, and uniqueness follows from uniqueness of the embedding.

## Sources

- [Luce, R. D. and Tukey, J. W. (1964). Simultaneous conjoint measurement: a new type of fundamental measurement. Journal of Mathematical Psychology 1, 1-27.](https://doi.org/10.1016/0022-2496(64)90015-x)
