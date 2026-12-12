# Szalay clear advice and extreme options

When an agent must exert costly effort to learn the state before choosing, the principal gains by removing moderate safe options, forcing extreme choices that make information more valuable to the agent and raise information acquisition.

**Setting.** The state $\theta$ has a symmetric distribution about $0$. The agent chooses information effort $e\ge0$ at cost $k(e)$, strictly increasing and convex with $k(0)=0$, observing a signal whose precision rises with $e$, then chooses $a$ from a delegation set $D$. Principal and agent share the decision payoff $-(a-\theta)^2$, but only the agent bears $k(e)$. The uninformed optimal action is $a=0$.

**Theorem (Szalay 2005).** If inducing positive information acquisition is valuable to the principal, the optimal delegation set excludes an open interval around the safe action: for some $c>0$,

$$
D^*\cap(-c,c)=\emptyset ,
$$

so the agent must choose an extreme option, and equilibrium effort is strictly higher than under full discretion $D=\mathbb{R}$.

## Expansion

- Write the agent's effort choice as a function of the delegation set through the marginal value of information.
- Show that removing actions near $0$ lowers the payoff of acting uninformed more than that of acting informed, raising effort.
- Compare the first-order gain from higher effort with the second-order loss from restricting choices near $0$.

## Depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Proof depends on

None.

## Sources

- [Szalay (2005), The Economics of Clear Advice and Extreme Options, Review of Economic Studies 72, 1173–1198](https://doi.org/10.1111/0034-6527.00366)
