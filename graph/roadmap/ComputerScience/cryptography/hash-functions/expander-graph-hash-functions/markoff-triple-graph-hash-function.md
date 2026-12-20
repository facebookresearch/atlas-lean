# Markoff-triple graph cryptographic hash function

A Markoff-triple cryptographic hash function takes non-backtracking walks in the $3$-regular graph $\mathcal{G}_p$ of nonzero solutions to $x^2 + y^2 + z^2 = 3xyz \pmod{p}$ under Vieta involutions, basing collision and preimage resistance on path-finding in $\mathcal{G}_p$.

Let $p \ge 5$ be a prime and let $\mathcal{M}_p^* = \{(x, y, z) \in \mathbb{F}_p^3 \setminus \{(0, 0, 0)\} : x^2 + y^2 + z^2 = 3xyz\}$ be the set of nontrivial **Markoff triples** modulo $p$. The **Vieta involutions** $R_1, R_2, R_3$ act on $\mathcal{M}_p^*$ by

$$
R_1(x, y, z) = (3yz - x, y, z), \qquad R_2(x, y, z) = (x, 3xz - y, z), \qquad R_3(x, y, z) = (x, y, 3xy - z),
$$

defining a $3$-regular Schreier graph $\mathcal{G}_p$ on $\mathcal{M}_p^*$ (which Bourgain–Gamburd–Sarnak proved is connected for almost all primes $p$, and Chen proved has component sizes divisible by $p$).

Fixing a base triple $v_0 = (1, 1, 1) \in \mathcal{M}_p^*$, the **Markoff-triple hash function** $H_p : \{0, 1\}^\ell \to \mathcal{M}_p^*$ parses a bitstring $m = (b_1, \dots, b_\ell) \in \{0, 1\}^\ell$ as a non-backtracking walk in $\mathcal{G}_p$ (at each step choosing between the two Vieta involutions other than the one just applied, or equivalently applying the two generating rotations $L, R$ of the Markoff tree) and outputs the terminal triple $v_\ell \in \mathcal{M}_p^*$. Preimage and collision resistance rest on the hardness of finding explicit short paths between Markoff triples modulo $p$.

## Depends on

- [Non-backtracking expander-graph walk hash function](expander-graph-walk-hash-function.md)
- [Markoff graph modulo an integer](../../../../NumberTheory/diophantine-equations/pell-quadratic-equations/markoff-graph.md)
- [Markoff triples modulo an integer](../../../../NumberTheory/diophantine-equations/pell-quadratic-equations/markoff-triple.md)

## Proof depends on

None.

## Sources

- E. Fuchs, K. Lauter, M. Litman, and A. Tran, "A cryptographic hash function from Markoff triples", *La Matematica* **1** (2022), 344–364, [doi:10.1007/s44007-022-00018-9](https://doi.org/10.1007/s44007-022-00018-9), Section 3.
- J. Bourgain, A. Gamburd, and P. Sarnak, "Markoff triples and strong approximation", *Comptes Rendus Mathématique* **354** (2016), 131–135, [doi:10.1016/j.crma.2015.12.006](https://doi.org/10.1016/j.crma.2015.12.006).
