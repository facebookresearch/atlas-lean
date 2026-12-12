# Full characterization of Nash implementation

Moore and Repullo closed the gap left by Maskin's theorem: for any number of agents, at least two, they found conditions on a social choice correspondence, phrased through sets of outcomes each agent can reach by unilateral deviation, that are necessary and sufficient for Nash implementation.

**Setting.** There are $n\ge 2$ agents, an outcome set $A$, states $\Theta$ with complete and transitive preferences $R_i(\theta)$ on $A$, and a social choice correspondence $F$ with nonempty values. A normal-form mechanism $(M,g)$ implements $F$ in Nash equilibrium if at every $\theta$ the set of Nash equilibrium outcomes of the induced game equals $F(\theta)$. Write

$$
L_i(a,\theta)=\{b\in A: a\,R_i(\theta)\,b\},\qquad M_i(C,\phi)=\{c\in C: c\,R_i(\phi)\,d\ \text{for all }d\in C\}.
$$

- **Condition $\mu$.** There are a set $B\subseteq A$ and, for each $i$, $\theta$ and $a\in F(\theta)$, a set $C_i(a,\theta)$ with $a\in C_i(a,\theta)\subseteq L_i(a,\theta)\cap B$, such that for every $\phi$: (i) if $a\in M_i(C_i(a,\theta),\phi)$ for all $i$, then $a\in F(\phi)$; (ii) if $c\in M_i(C_i(a,\theta),\phi)$ and $c\in M_j(B,\phi)$ for all $j\ne i$, then $c\in F(\phi)$; (iii) if $c\in M_j(B,\phi)$ for all $j$, then $c\in F(\phi)$.
- **Condition $\mu 2$** (for $n=2$). Condition $\mu$ holds and in addition, for all $\theta,\phi$, $a\in F(\theta)$ and $b\in F(\phi)$, there is $e\in C_1(a,\theta)\cap C_2(b,\phi)$ such that for every $\psi$, if $e\in M_1(C_1(a,\theta),\psi)\cap M_2(C_2(b,\phi),\psi)$ then $e\in F(\psi)$.

**Theorem (Moore and Repullo 1990).** If $n\ge 3$, $F$ is Nash implementable if and only if it satisfies condition $\mu$. If $n=2$, $F$ is Nash implementable if and only if it satisfies condition $\mu 2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Necessity: given an implementing mechanism, let $B=g(M)$ and, for an equilibrium $m^*$ at $\theta$ with outcome $a$, let $C_i(a,\theta)=\{g(m_i,m^*_{-i}):m_i\in M_i\}$; each clause of $\mu$ describes a message profile that is a Nash equilibrium at $\phi$, so its outcome lies in $F(\phi)$.
- For $n=2$, the outcome $e=g(m_1^{b,\phi},m_2^{a,\theta})$ of the two equilibrium messages lies in both attainable sets and gives the extra clause of $\mu 2$.
- Sufficiency for $n\ge 3$: a canonical mechanism with announcements of an outcome, a state, an outcome in $C_i$ and an integer; unanimity yields $a$, a single dissenter $i$ gets an element of $C_i(a,\theta)$, and other profiles trigger an integer game over $B$, with clauses (i) to (iii) matching these three cases.
- Sufficiency for $n=2$ replaces the single-dissenter rule by the outcome $e$ when the two agents announce different pairs, which the additional clause of $\mu 2$ controls.

## Sources

- [Moore and Repullo, Nash Implementation: A Full Characterization, Econometrica 58 (1990)](https://doi.org/10.2307/2938301)
