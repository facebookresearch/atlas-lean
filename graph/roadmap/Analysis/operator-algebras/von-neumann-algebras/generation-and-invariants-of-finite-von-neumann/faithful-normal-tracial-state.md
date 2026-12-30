# Faithful normal tracial states

Let $M\subseteq B(H)$ be a unital, weak-operator-closed complex
$*$-subalgebra of the bounded operators on a complex Hilbert space $H$.
A **faithful normal tracial state** on $M$ is a complex-linear functional
$\tau:M\to\mathbb C$ with the following properties:

- It is a state: $\tau(1)=1$ and $\tau(x^*x)$ is real and nonnegative for every $x\in M$.
- It is faithful: $\tau(x^*x)=0$ implies $x=0$.
- It is normal: it is continuous for the ultraweak topology on $M$.
- It is tracial: $\tau(xy)=\tau(yx)$ for all $x,y\in M$.

## Depends on

- [Ultraweak topology from trace-class operators](ultraweak-operator-topology.md)
- [C*-algebras](../../cstar-foundations/cstar-algebra.md), here with identity
- [Weak operator closure of a concrete von Neumann algebra](../generated/is-closed-wot.md)

## Proof depends on

None.

## Expansion

Link the definition of the weak operator topology on $B(H)$ for arbitrary
complex Hilbert spaces. Distinguish the topology used for closure of $M$
from the ultraweak topology used for continuity of $\tau$.

## Sources

- Adrian Ioana, [*Von Neumann Algebras*](https://mathweb.ucsd.edu/~aioana/von%20Neumann%20algebras.pdf), UC San Diego graduate lecture notes, Winter 2019, Definitions 2.1, 5.8, 10.1–10.2 and Remark 10.11 (weak-star formulation of normality).
- Jesse Peterson, [*Notes on von Neumann algebras*](https://math.vanderbilt.edu/peters10/teaching/spring2013/vonNeumannAlgebras.pdf), Vanderbilt University, April 5, 2013, §2.4, p. 25 (weak operator topology), §2.5, p. 28 (unital convention), Proposition 2.6.7, p. 31, and §4.2, p. 59, before Lemma 4.2.1 (normality).
