# Efficient exit and diverse preferences

A [dynamic direct mechanism](dynamic-direct-mechanisms-and-marginal-contributions.md) satisfies *efficient exit* if, whenever agent $i$'s state $\theta_{i\tau}$ at period $\tau$ makes the event $a^*_t(\theta_t) \ne a^*_{-i}(\theta_t)$ have probability zero for all $t \ge \tau$, agent $i$'s transfer at that period is $0$.

The environment has *diverse preferences* if for every agent $i$:

1. there is an absorbing state $\underline\theta_i$ with $v_i(a, \underline\theta_i) = 0$ for all $a$ and $F_i(\underline\theta_i; a, \underline\theta_i) = 1$; and
2. for every allocation $a$ and $x \ge 0$ there is a state $\theta_i^{ax}$ with $v_i(a_t, \theta_i^{ax}) = x$ if $a_t = a$ and $0$ otherwise, from which the next state is $\underline\theta_i$ with probability one under every allocation.

## Depends on

- [Dynamic direct mechanisms and marginal contributions](dynamic-direct-mechanisms-and-marginal-contributions.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ECTA7260, Section 4, Definition 1 and Assumption 1 (p. 781).
