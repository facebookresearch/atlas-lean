# Periodic histories for undetermined coordinates

Fix a complete network with binary input held fixed. Let $x$ be a
ternary fixed point of the excitation map extended separately in each
coordinate by agreement over all binary fillings, with $\bot$ for
disagreement. Suppose at least one coordinate of $x$ is $\bot$.

For every real $D>0$ there is a history $h$ with delay bound $D$ and
period $4D/5$ such that, for each coordinate $i$,

$$
\{h_i(t):0\le t < 4D/5\} =
\begin{cases}
\{x_i\} &\text{if } x_i\in\{0,1\},\\
\{0,1\} &\text{if } x_i=\bot .
\end{cases}
$$

Here a period need not be the least period. The initial state may be
chosen as part of the history.

## Expansion

Verify the simultaneous updates using only pre-change excitations and
check all response deadlines, including intervals crossing a period
boundary. Check identity gates, negations and disjunctions with one
determined argument.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Histories with up-bounded inertial delays](up-bounded-inertial-histories.md)
- [Ternary extension of a Boolean function](ternary-extension-of-a-boolean-function.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.1 and 2.3, and §2.7.1, pp. 92–95 (not read; unverified).
