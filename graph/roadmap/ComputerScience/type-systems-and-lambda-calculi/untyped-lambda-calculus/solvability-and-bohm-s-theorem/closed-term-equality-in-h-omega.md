# Closed-term equality in the λ-theory Hω

Work with untyped λ-terms. A term is closed if it has no free variables. Write $[N/x]U$ for capture-avoiding substitution of a term $N$ for the free occurrences of the variable $x$ in the term $U$. Set $\Omega=(\lambda x.xx)(\lambda x.xx)$. A closed term is unsolvable if no finite list of closed arguments makes its application to that list β-convertible to the identity combinator $\lambda x.x$.

**Definition.** Equality in $\mathcal H\omega$, written $=_\omega$, is the least binary relation on closed untyped λ-terms containing the following axioms and closed under the following rules. In these clauses $M,N,P,Q$ are closed terms; $x,z$ are variables; and $U,X,Y$ may be open subject to the conditions stated.

1. **Identity.** $M=_\omega M$.
2. **Closed β-conversion.** If $(\lambda x.U)N$ is closed, then $(\lambda x.U)N=_\omega[N/x]U$ and $[N/x]U=_\omega(\lambda x.U)N$.
3. **Closed unsolvables.** If $M$ is unsolvable, then $M=_\omega\Omega$ and $\Omega=_\omega M$.
4. **Substitution of equals.** If $X,Y$ have no free variables other than possibly $z$, then $[M/z]X=_\omega[M/z]Y$ and $M=_\omega N$ imply $[N/z]X=_\omega[N/z]Y$.
5. **The ω-rule.** If $PM=_\omega QM$ for every closed untyped λ-term $M$, then $P=_\omega Q$.

## Depends on

- [β-reduction](../beta-reduction-and-confluence/beta-reduction.md)
- [Head normal forms and solvable terms](head-normal-forms-and-solvable-terms.md)

## Remarks

The second β equation printed in Definition 2.1(2) repeats the contractum on both sides. The reverse equation in the definition above does not change the generated relation. If a closed redex $A$ contracts to $C$, apply substitution of equals to $A=_\omega A$ and $A=_\omega C$, with $X=z$ and $Y=A$, to obtain $C=_\omega A$.

## Sources

- Benedetto Intrigila and Richard Statman, *Solution of a Problem of Barendregt on Sensible λ-Theories*, Logical Methods in Computer Science 2(4), paper 5 (2006), <https://doi.org/10.2168/LMCS-2(4:5)2006>; Section 2 and Definition 2.1, and Section 3 for agreement with the usual theory. See the [arXiv v2 PDF](https://arxiv.org/pdf/cs/0609080v2).
