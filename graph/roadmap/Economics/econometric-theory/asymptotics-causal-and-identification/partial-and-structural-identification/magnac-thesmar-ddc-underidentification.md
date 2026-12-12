# Magnac-Thesmar underidentification of dynamic discrete choice

Magnac and Thesmar showed that dynamic discrete choice models are not identified from choice probabilities and transitions: for any discount factor, shock distribution and reference utility, some utilities rationalize the data, while exclusion restrictions on states can restore identification.

**Setting.** The single-agent dynamic discrete choice model with finite state space $X$, actions $\{0,\dots,J\}$, and observed CCPs $p(a\mid x)>0$ and transitions $F(x'\mid x,a)$. The primitives are current utilities $u(x,a)$, the discount factor $\beta\in[0,1)$ and the shock law $G$, assumed known, absolutely continuous with full support.

**Theorem (Magnac and Thesmar 2002).** For every $\beta\in[0,1)$, every such $G$ and every specification of $u(\cdot,0)$, there exist utilities $u(\cdot,a)$, $a=1,\dots,J$, such that the model generates the observed $p$ and $F$; explicitly, with $\psi$ the Hotz-Miller inversion and $\bar V$ the implied integrated value function,

$$
u(x,a)=u(x,0)+\psi_a\big(p(\cdot\mid x)\big)+\beta\sum_{x'\in X}\big(F(x'\mid x,0)-F(x'\mid x,a)\big)\bar V(x').
$$

Hence the primitives are not identified without further restrictions. If some state variables shift transitions but are excluded from current utilities, the resulting restrictions on the right side can identify $\beta$ and the utilities.

## Expansion

- Fix $\beta$, $G$ and $u(\cdot,0)$ and solve the Bellman equation for the reference action to determine $\bar V$ from CCPs and transitions.
- Use the Hotz-Miller inversion to define the remaining utilities so that the implied value differences reproduce the CCPs.
- Count restrictions to show exclusion restrictions add equations that can pin down $\beta$ and the utilities.

## Depends on

- [Hotz-Miller conditional choice probability inversion](hotz-miller-ccp-inversion.md)
- [Single-agent dynamic discrete choice model](dynamic-discrete-choice-model.md)

## Proof depends on

None.

## Sources

- [T. Magnac and D. Thesmar, Identifying Dynamic Discrete Decision Processes, Econometrica 70 (2002), 801-816](https://doi.org/10.1111/1468-0262.00306)
