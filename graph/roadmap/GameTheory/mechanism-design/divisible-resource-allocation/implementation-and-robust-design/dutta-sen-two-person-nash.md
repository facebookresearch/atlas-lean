# Two-person Nash implementation

With only two agents a deviation cannot be attributed to a single dissenter, so Maskin's sufficiency argument fails; Dutta and Sen showed that Nash implementability is then characterized by monotonicity together with an intersection requirement on the outcomes each agent can force by deviating.

**Setting.** There are two agents $N=\{1,2\}$, an outcome set $A$, states $\Theta$ with complete and transitive preferences $R_i(\theta)$, and a social choice correspondence $F$ with nonempty values. With $L_i(a,\theta)$ the weak lower contour set of $a$ for $i$ at $\theta$ and $M_i(C,\psi)$ the set of weakly best elements of $C$ for $i$ at $\psi$:

- **Condition $\beta$.** There are a set $B\subseteq A$ and, for each $i$, $\theta$ and $a\in F(\theta)$, a set $C_i(a,\theta)$ with $a\in C_i(a,\theta)\subseteq L_i(a,\theta)\cap B$, such that for all $\theta,\phi,\psi$, $a\in F(\theta)$ and $b\in F(\phi)$:
- (a) if $a\in M_1(C_1(a,\theta),\psi)\cap M_2(C_2(a,\theta),\psi)$ then $a\in F(\psi)$;
- (b) for each $\theta,\phi,a,b$, there exists $e\in C_1(a,\theta)\cap C_2(b,\phi)$ such that, for every $\psi$, if $e\in M_1(C_1(a,\theta),\psi)\cap M_2(C_2(b,\phi),\psi)$, then $e\in F(\psi)$;
- (c) if $c\in M_1(C_1(a,\theta),\psi)\cap M_2(B,\psi)$ or $c\in M_1(B,\psi)\cap M_2(C_2(a,\theta),\psi)$, then $c\in F(\psi)$;
- (d) if $c\in M_1(B,\psi)\cap M_2(B,\psi)$ then $c\in F(\psi)$.

**Theorem (Dutta and Sen 1991).** A two-person social choice correspondence $F$ is Nash implementable if and only if it satisfies condition $\beta$. Clause (a), with $C_i(a,\theta)\subseteq L_i(a,\theta)$, implies that $F$ is Maskin monotone, and clause (b) is the intersection requirement specific to two agents. Condition $\beta$ is the condition $\mu 2$ of Moore and Repullo in the [full characterization of Nash implementation](moore-repullo-nash-characterization.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: for an implementing mechanism take $B=g(M)$ and $C_i(a,\theta)$ the outcomes agent $i$ reaches by unilateral deviation from an equilibrium with outcome $a$ at $\theta$; equilibrium conditions give (a), (c), (d).
- For (b), combine agent 1's equilibrium message for $(b,\phi)$ with agent 2's for $(a,\theta)$; its outcome $e$ is reachable by agent 1 from the equilibrium for $(a,\theta)$ and by agent 2 from the equilibrium for $(b,\phi)$, and it is a Nash equilibrium outcome at any $\psi$ where it is best in both sets.
- Sufficiency: a canonical two-agent mechanism announces pairs $(a,\theta)$; agreement yields $a$, disagreement yields the element $e$ of clause (b), and unilateral offers and integer games over $B$ realize the remaining clauses.

## Sources

- [Dutta and Sen, A Necessary and Sufficient Condition for Two-Person Nash Implementation, Review of Economic Studies 58 (1991)](https://doi.org/10.2307/2298049)
