# Cremer-McLean spanning condition

The Crémer–McLean condition requires that no type's belief about the other agents' types be a nonnegative combination of the beliefs of its other types; under it, side bets on others' reports make every misreport strictly costly, which allows a designer to extract all informational rents.

**Setting.** There are $n\ge 2$ agents. Agent $i$ has a finite type set $T_i$ and $T=T_1\times\dots\times T_n$ carries a joint prior $\pi$ whose marginals satisfy $\pi_i(t_i)=\sum_{t_{-i}}\pi(t_i,t_{-i})>0$ for every $t_i$. The belief of type $t_i$ is the vector $\pi(\cdot\mid t_i)\in\mathbb{R}^{T_{-i}}$ with

$$
\pi(t_{-i}\mid t_i)=\frac{\pi(t_i,t_{-i})}{\pi_i(t_i)} .
$$

**Definition (Crémer–McLean spanning condition).** The prior $\pi$ satisfies the condition for agent $i$ if for no $t_i\in T_i$ are there numbers $\lambda(s_i)\ge 0$, $s_i\ne t_i$, with

$$
\pi(\cdot\mid t_i)=\sum_{s_i\in T_i\setminus\{t_i\}}\lambda(s_i)\,\pi(\cdot\mid s_i) .
$$

It satisfies the condition if this holds for every agent.

**Remarks.**

- Both sides are probability vectors, so any such weights sum to one: the condition says that no belief lies in the convex hull of the agent's other beliefs.
- With independent types and $\lvert T_i\rvert\ge 2$ all beliefs of agent $i$ coincide, so the condition fails.
- When the agents are the bidders in an auction, the condition holds exactly if for every choice of their values some Bayesian incentive-compatible auction extracts the full surplus: see [Crémer–McLean full surplus extraction with correlated types](../../single-parameter-auctions/cr-mer-mclean-full-surplus-extraction-with-correlated-types.md).
- By Farkas' lemma the condition for agent $i$ is equivalent to the existence, for each $s_i\in T_i$, of charges $c_i(s_i,\cdot):T_{-i}\to\mathbb{R}$ with zero expected cost for the type that truly is $s_i$ and strictly positive expected cost for every other type:

$$
\sum_{t_{-i}}c_i(s_i,t_{-i})\,\pi(t_{-i}\mid s_i)=0,\qquad \sum_{t_{-i}}c_i(s_i,t_{-i})\,\pi(t_{-i}\mid t_i)>0\quad(t_i\ne s_i).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [McAfee and Reny, Correlated Information and Mechanism Design, Econometrica 60 (1992)](https://doi.org/10.2307/2951601)
