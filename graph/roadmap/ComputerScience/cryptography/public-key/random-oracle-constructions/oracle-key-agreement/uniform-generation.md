# Uniform witness generation if P equals NP

Assume $\mathsf{P}=\mathsf{NP}$. Let $R$ be a relation on bitstrings decidable in time polynomial in $|x|+|y|$, with $|y|$ bounded by a polynomial in $|x|$ whenever $R(x,y)$ holds. Write $W_x=\{y:R(x,y)\}$.

There is a probabilistic Turing machine with a worst-case polynomial time bound that, on input $x$, returns either a member of $W_x$ or a failure symbol. If $W_x$ is nonempty, the probability of returning a member is at least $1/2$, and conditional on doing so the output is exactly uniform on $W_x$. If $W_x$ is empty the machine always reports failure.

## Depends on

- [The complexity class P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class FNP](../../../../../TheoryOfComputation/complexity-classes/total-search-problems/fnp.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Uniform distribution on a finite set](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)

## Proof depends on

- [The class $\Sigma_k^p$](../../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [If P = NP then the polynomial hierarchy collapses to P](../../../../../TheoryOfComputation/complexity-classes/polynomial-hierarchy/ph-collapses.md)
- Uniform generation with a $\Sigma_2^p$ oracle (Jerrum, Valiant and Vazirani, as stated in Rudich’s Theorem 5.1).

## Expansion

- State uniform generation with a $\Sigma_2^p$ oracle (Jerrum, Valiant and Vazirani, as stated in Rudich’s Theorem 5.1) on its own page and link it under Proof depends on.

## Sources

- S. Rudich, [*Limits on the Provable Consequences of One-way Functions*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/Archive/CSD-88-468.pdf), PhD dissertation, University of California, Berkeley, 1988, §§5.1–5.2 (pp. 7–8) for the relation and failure convention, §5.3, Theorems 5.1 and 5.2 (p. 8) for generation with an oracle and under the equality of the classes.
