# Chen's game-theoretic analysis of public avoidance behavior during epidemics

When individuals choose contact avoidance to balance a convex cost against infection hazard, the symmetric Nash avoidance level is unique, nondecreasing in prevalence and below the socially optimal level, and in a supercritical SIS epidemic self-interested avoidance leaves a positive endemic prevalence.

Let each individual choose avoidance $a\in[0,1]$ at cost rate $C(a)$, with $C$ twice differentiable, increasing and strictly convex, $C(0)=0$, and face infection hazard $h=\beta(1-a)(1-\bar a)I$, where $\bar a$ is the population-average avoidance, $I\in[0,1]$ the prevalence and $\beta>0$; infection costs $L>0$, and the individual minimizes the cost rate $C(a)+Lh$. A symmetric Nash equilibrium is $a^*$ minimizing $C(a)+L\beta(1-a)(1-a^*)I$ over $a\in[0,1]$.

**Theorem (Chen, 2012).** Under the hypotheses above, for each $I$ there is a unique symmetric Nash equilibrium $a^*(I)$: $a^*(I)=0$ if $C'(0)\ge L\beta I$, and otherwise $a^*(I)\in(0,1)$ is the unique solution of

$$
C'\bigl(a^*\bigr)=L\beta\bigl(1-a^*\bigr)I ,
$$

$a^*(I)$ is nondecreasing and continuous in $I$, and the socially optimal common level $a^{\mathrm{opt}}(I)$, solving $C'(a)=2L\beta(1-a)I$ when positive, satisfies $a^{\mathrm{opt}}(I)>a^*(I)$ whenever $a^*(I)>0$. If moreover the SIS dynamics $\dot I=\beta(1-a^*(I))^2(1-I)I-\gamma I$ have $\beta>\gamma>0$, then they have an equilibrium $I^*\in(0,1)$, so self-interested avoidance does not eliminate the disease.

## Depends on

None.

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Equilibrium social distancing as a pointwise best response](../../sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/social-distancing-games/equilibrium-social-distancing-as-a-pointwise-best-response.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Individual payoff with avoidance cost and infection risk depending on own and average avoidance.
2. Existence and uniqueness of the symmetric Nash equilibrium and its comparative statics.
3. Social optimum and the coupled SIS dynamics with positive equilibrium prevalence.

## Sources

- [F. Chen, *A mathematical analysis of public avoidance behavior during epidemics using game theory*, Journal of Theoretical Biology 302 (2012), 18-28](https://doi.org/10.1016/j.jtbi.2012.03.002)
