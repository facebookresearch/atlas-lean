# Ellis foundations for optimal inattention

Ellis characterizes state-contingent choice by an agent who first selects which information partition to attend to, from a feasible set, and then chooses optimally given what she learns.

**Setting.** $\Omega$ is a finite state space, outcomes form a convex set, and acts are maps from $\Omega$ to outcomes. For each nonempty compact menu $F$ of acts and state $\omega$, $c_\omega(F)\subseteq F$ is the nonempty set of acts chosen in $\omega$. An attention constraint is a nonempty set $\Pi$ of partitions of $\Omega$; $P(\omega)$ is the cell of $P$ containing $\omega$.

**Theorem (Ellis 2018, constrained attention).** If $(c_\omega)$ satisfies INRA, Strong ACI, Monotonicity, SC, Continuity and Unboundedness on the paper's choice domain, then there are an affine utility $u$, a full-support prior $\mu$ and an attention constraint $\Pi$ such that, for every $F$, some partition

$$
P^*\in\arg\max_{P\in\Pi}\ \sum_{E\in P}\mu(E)\max_{f\in F}\mathbb{E}_\mu\bigl[u\circ f\mid E\bigr]
$$

satisfies $c_\omega(F)=\arg\max_{f\in F}\mathbb{E}_\mu[u\circ f\mid P^*(\omega)]$ for all $\omega$. The constrained-attention axioms are generically necessary in the sense of the paper's Theorem 2. The prior need not be unique: under fully revealing attention each conditional choice is independent of the prior. In the general costly-attention model, the paper's identification theorem assumes that every nontrivial partition has positive cost.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Axioms on choices within a fixed state deliver affine utility and conditional expected utility on each cell.
- Variation of choices across states reveals the partition attended to at each menu.
- An independence-type axiom across menus aggregates conditional beliefs into one prior and recovers the feasible set of partitions.

## Sources

- [Foundations for optimal inattention](https://doi.org/10.1016/j.jet.2017.10.004) — Ellis, A. (2018), Journal of Economic Theory 173, 56–94.
