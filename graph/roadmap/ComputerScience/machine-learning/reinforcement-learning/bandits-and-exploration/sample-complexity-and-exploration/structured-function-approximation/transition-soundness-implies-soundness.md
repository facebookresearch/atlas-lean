# Action-gap tail bounds control uniform value loss

Consider a Markov decision process with an integer horizon $H\ge1$, a state space $\mathcal S$ that is a Borel subset of a Euclidean space and carries the trace Borel $\sigma$-algebra, a fixed starting state $s_1\in\mathcal S$, and a finite nonempty action set $\mathcal A$. A probability kernel gives the joint law of the reward and next state for each current state and action, with rewards in $[0,1]$ almost surely. Set $\mathcal S_1=\{s_1\}$; for $1\le h<H$, let $\mathcal S_{h+1}$ be the union of the supports of the next-state laws over $s\in\mathcal S_h$ and $a\in\mathcal A$. The support consists of states whose every relative open neighborhood has positive probability. A memoryless policy $\pi$ specifies, for each $1\le h\le H$, a probability kernel $\pi_h$ from $\mathcal S$ to $\mathcal A$, with all subsets of $\mathcal A$ measurable. At stage $h$ in state $s$, the policy draws its action from $\pi_h(\cdot\mid s)$. Let $v_h^\pi(s)$ be its expected total reward from stage $h$ through stage $H$ when started in $s$. Let $q_h^\star(s,a)$ be the maximal expected total reward over those stages when the first action is fixed to $a$, and set $v_h^\star(s)=\max_{a\in\mathcal A}q_h^\star(s,a)$. Define the action gap by $\Delta_h(s,a)=v_h^\star(s)-q_h^\star(s,a)$.

Let $\delta\ge0$ and $0<\zeta\le1$. If $\Pr_{A\sim\pi_h(\cdot\mid s)}(\Delta_h(s,A)\ge\delta)\le\zeta$ for every $1\le h\le H$ and $s\in\mathcal S_h$, then

$$
\sup_{1\le h\le H,\ s\in\mathcal S_h} \bigl(v_h^\star(s)-v_h^\pi(s)\bigr)\le H\delta+\frac{H(H+1)}{2}\zeta.
$$

## Depends on

- [Probability measure](../../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- G. Weisz, P. Amortila and Cs. Szepesvári, "Exponential Lower Bounds for Planning in MDPs With Linearly-Realizable Optimal Action-Value Functions", Algorithmic Learning Theory (ALT 2021), PMLR 132:1237–1264, arXiv:2010.01374v2, Section 3, Proposition 6, proof of claim 1, p. 8.
