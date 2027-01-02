# Moore-Repullo condition C+ suffices for SPE implementation

Moore and Repullo showed that sequential mechanisms implement far more than Maskin-monotone rules: with three or more agents, every social choice function satisfying their chain condition C+ is the unique subgame-perfect equilibrium outcome of a finite-stage mechanism.

**Setting.** Use the framework of [subgame-perfect implementation](subgame-perfect-implementation.md) with $n\ge 3$ agents and a social choice function $f:\Theta\to A$. An outcome $b$ is maximal for agent $i$ at state $\phi$ if $b\,R_i(\phi)\,c$ for every $c\in A$.

- **Condition C+.** For every ordered pair of states $\theta,\phi$ with $f(\theta)\ne f(\phi)$, select a chain $a_0=f(\theta),a_1,\ldots,a_{\ell+1}$ and agents $j(0),\ldots,j(\ell)$ such that $a_k\,R_{j(k)}(\theta)\,a_{k+1}$ for $0\le k\le \ell$ and $a_{\ell+1}\,P_{j(\ell)}(\phi)\,a_\ell$. The lengths have a common finite bound. Let $Q$ be the set of all outcomes in the selected chains, together with any outcome chosen at every state. There is a set $B$ with $Q\subseteq B\subseteq A$ such that at every state the agents' maximal sets relative to $B$ are nonempty, pairwise disjoint, and disjoint from $Q$.

**Theorem (Moore and Repullo 1988, Theorem 2).** If $n\ge 3$ and $f$ satisfies condition C+, then there is an extensive-form mechanism $\Gamma$ with finitely many stages such that

$$
g\bigl(\mathrm{SPE}(\Gamma,\theta)\bigr)=\{f(\theta)\}\qquad\text{for every }\theta\in\Theta .
$$

**Remark.** The chain in condition C+ witnesses that a state $\phi$ can be distinguished from $\theta$ by a sequence of tests along which some agent's preference reverses; with $\ell=0$ the clause reduces to the familiar reversal used for Maskin monotonicity, and longer chains let a finite-stage mechanism exploit reversals at outcomes other than $f(\theta)$ itself.

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Expansion

- Stage one: every agent announces a state, an outcome and an integer; unanimous or near-unanimous announcements of $\theta$ move play to the challenge phase for $\theta$, and at other profiles the announced integers decide whose outcome from $B$ is chosen.
- Challenge phase: after a dissent claiming $\phi$, the agents $j(0),\dots,j(\ell)$ of the selected chain $a_0,\dots,a_{\ell+1}$ move in turn, agent $j(k)$ choosing between accepting $a_k$ and passing on to the next step. By the comparisons $a_k\,R_{j(k)}(\theta)\,a_{k+1}$, accepting at each step is one backward-induction continuation at $\theta$. An indifferent agent can also pass on, already for $\ell=0$, so ruling out other outcomes requires the full challenge rules. The strict reversal for $j(\ell)$ at $\phi$ alone does not upset a false announcement of $\theta$, because an earlier agent of the chain may still accept $a_0$; the rules of the challenge phase that turn the chain into a proof have to be taken from the source.
- Every subgame must have an equilibrium, also one that is never reached, since a subgame-perfect equilibrium induces a Nash equilibrium in each subgame. So the profiles that lead to the integer contest, as distinct from near unanimity, which leads to a challenge, are excluded at the announcement stage and not by a subgame without equilibrium: at every state each agent has best outcomes in $B$, no outcome is best for two agents, and no outcome of $Q$ is best for any agent, so at such a profile some agent gains by changing her own announcement.
- It remains to give equilibrium play in every continuation, to show by backward induction that truthful announcement without challenge is subgame perfect at $\theta$, and to show that every subgame-perfect equilibrium yields $f(\theta)$.

## Sources

- [Moore and Repullo, Subgame Perfect Implementation, Econometrica 56 (1988)](https://doi.org/10.2307/1911364)
