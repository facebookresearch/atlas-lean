# Dubra–Maccheroni–Ok expected multi-utility theorem

Dubra, Maccheroni and Ok proved that an incomplete preference over lotteries satisfies independence and continuity exactly when it is unanimous agreement among a set of expected utility rankings.

**Setting.** Let $Z$ be a compact metric space and $\Delta(Z)$ the set of Borel probability measures on $Z$ with the topology of weak convergence. Let $\succsim$ be a reflexive and transitive relation on $\Delta(Z)$. It satisfies *independence* if for all $p,q,r$ and $\alpha \in (0,1]$, $p \succsim q$ holds if and only if $\alpha p + (1-\alpha) r \succsim \alpha q + (1-\alpha) r$, and *continuity* if $\succsim$ is a closed subset of $\Delta(Z) \times \Delta(Z)$.

**Theorem (Dubra, Maccheroni and Ok 2004).** The relation $\succsim$ satisfies independence and continuity if and only if there is a nonempty set $\mathcal{U}$ of continuous real functions on $Z$ such that

$$
p \succsim q \iff \int_Z u\,dp \ge \int_Z u\,dq \quad \text{for every } u \in \mathcal{U}.
$$

**Remarks.** The set $\mathcal{U}$ is unique up to the closed convex cone it generates together with the constant functions. Completeness holds exactly when $\mathcal{U}$ can be taken to be a single function. The equality relation is represented by $\mathcal{U}$ equal to all continuous functions.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Form the cone of signed measures $\lambda(p - q)$ with $\lambda \ge 0$ and $p \succsim q$; independence makes it convex and continuity makes it weak-star closed.
- Riesz duality identifies continuous linear functionals with continuous functions on $Z$.
- A separating hyperplane argument writes the closed cone as the intersection of the half-spaces it lies in, and the corresponding functions form $\mathcal{U}$.

## Sources

- [Dubra, J., Maccheroni, F. and Ok, E. A. (2004). Expected utility theory without the completeness axiom. Journal of Economic Theory 115, 118-133.](https://doi.org/10.1016/s0022-0531(03)00166-2)
