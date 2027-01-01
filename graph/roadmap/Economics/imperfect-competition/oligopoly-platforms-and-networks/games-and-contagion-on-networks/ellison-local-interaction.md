# Ellison local interaction and coordination

With noisy best responses to neighbours on a circle, play concentrates on the risk-dominant equilibrium as noise vanishes, and the waiting time to reach it grows like a fixed power of the inverse noise, independent of population size.

**Setting.** A symmetric $2\times 2$ coordination game has payoffs $a=u(A,A)$, $b=u(A,B)$, $c=u(B,A)$, $d=u(B,B)$ with $a>c$ and $d>b$, and $A$ is strictly risk dominant: $a-c>d-b$. Let $q^*=(d-b)/((a-c)+(d-b))\in(0,\tfrac12)$. Under local interaction, $N\ge 3$ players sit on a circle and each plays the game against its two immediate neighbours; each period every player chooses a best response to its neighbours' previous actions with probability $1-\varepsilon$ and a uniformly random action with probability $\varepsilon$, all mutations and random actions being independent across players and periods. Under uniform matching each player instead best responds to the average action of all $N-1$ others. Let $W_\varepsilon$ be the expected first time the state all-$A$ is reached from all-$B$.

**Theorem (Ellison 1993).**

1. With local interaction the stationary distribution converges, as $\varepsilon\to 0$, to the point mass on all-$A$. Under uniform matching the risk-dominance selection statement is for sufficiently large $N$, so that the discrete mutation thresholds distinguish the two basins; small populations can have equal thresholds despite strict risk dominance.
2. Under local interaction, $\limsup_{\varepsilon\to 0}\log W_\varepsilon/\log(1/\varepsilon)\le 2$ for every $N$.
3. Under uniform matching, $\liminf_{\varepsilon\to 0}\log W_\varepsilon/\log(1/\varepsilon)\ge q^*(N-1)$, which grows linearly in $N$.

## Expansion

- Risk dominance means a player with one $A$-neighbour and one $B$-neighbour strictly prefers $A$, since $a+b>c+d$.
- From all-$B$, two adjacent mutations to $A$ create a block that grows by two players per period without further mutations, giving the exponent $2$.
- Under uniform matching, leaving the basin of all-$B$ requires at least $q^*(N-1)$ simultaneous mutations; a radius–coradius comparison yields stochastic stability of all-$A$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ellison, G. (1993). Learning, local interaction, and coordination. Econometrica 61(5), 1047–1071. [doi:10.2307/2951493](https://doi.org/10.2307/2951493)
