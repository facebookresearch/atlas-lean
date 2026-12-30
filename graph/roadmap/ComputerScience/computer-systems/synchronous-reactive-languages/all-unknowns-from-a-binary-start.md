# A binary start giving all unknowns in Algorithm A

Fix any binary input of a complete network. Let $q$ have every input
copy opposite to its input bit and every wire at $0$. Set each negation
gate to $0$ and each disjunction or identity gate to $1$.

Algorithm A, which joins the current vector with the separately extended
excitations in the order with unknown above both bits, satisfies

$$
A(q)=\Omega,
$$

where $\Omega$ is the all-unknown vector. This prescription also covers
no inputs, no gates and the empty network.

## Expansion

Verify the initial excitations and the update at each wire, including
feedback, repeated arguments and unused inputs.

## Depends on

- [Complete network of a Boolean equation system](complete-network-of-a-boolean-equation-system.md)
- [Termination of ternary Algorithms A and B](ternary-simulation-termination.md)

## Proof depends on

None.

## Sources

The result is derived here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §2.7.1, pp. 92–95, Propositions 2.81 and 2.84 and Lemmas 2.82–2.83 (not read; unverified).
