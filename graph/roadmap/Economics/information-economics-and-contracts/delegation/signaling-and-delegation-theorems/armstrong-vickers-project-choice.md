# Armstrong–Vickers delegated project choice

When an agent privately discovers projects and proposes one, the principal optimally commits to a permission set that accepts a project exactly when its payoff to the principal clears a threshold depending on the agent's private benefit from it.

**Setting.** Each project has verifiable characteristics $(u,v)$: payoff $u$ to the principal and private benefit $v$ to the agent. The agent privately finds a random set of projects with i.i.d. characteristics and proposes at most one; the principal commits in advance to a permission set $P$ of characteristics, cannot pay transfers, and sees only the proposed project. The agent proposes the permitted available project with the highest $v$, breaking ties in the principal's favor, and proposes nothing if that would give it less than $0$.

**Theorem (Armstrong and Vickers 2010).** Under their regularity conditions on the distribution of projects, an optimal permission set takes the threshold form

$$
P^*=\{(u,v):u\ge r(v)\}
$$

for a function $r$ they characterize, so the principal's acceptance standard varies with the agent's private benefit from the project.

## Expansion

- Reduce the principal's problem to the choice of which characteristic pairs to permit, given the agent's highest-benefit selection rule.
- Show by an exchange argument that within each level of $v$, permitting a project with higher $u$ is beneficial, giving a threshold in $u$.
- Characterize $r$ through first-order conditions balancing the direct gain from a permitted project against the induced shift in the agent's selection.

## Depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Proof depends on

None.

## Sources

- [Armstrong, M. and Vickers, J. (2010), A Model of Delegated Project Choice, Econometrica 78, 213–244, Lemma 1](https://kylewoodward.com/blog-data/pdfs/references/armstrong+vickers-econometrica-2010A.pdf)
