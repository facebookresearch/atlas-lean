# Equality in the sensible λ-theory Hω

Write $=_\omega$ for provable equality of **closed**, untyped λ-terms. The theory $\mathcal H$ extends
β-conversion by identifying every closed unsolvable term with $\Omega=(\lambda x.xx)(\lambda x.xx)$.
The theory $\mathcal H\omega$ is its closure under the ω-rule.

In the closed-equation presentation, $=_\omega$ is the least relation with these axioms and rules.
Write $U[N/x]$ for capture-avoiding substitution.

- Every closed $M$ satisfies $M=_\omega M$. For a closed redex $(\lambda x.U)N$, one has $(\lambda x.U)N=_\omega U[N/x]$.
- If $M$ is closed and unsolvable, both $M=_\omega\Omega$ and $\Omega=_\omega M$ are axioms.
- If $M,N$ are closed and $X,Y$ have no free variable other than possibly $z$, then $X[M/z]=_\omega Y[M/z]$
  and $M=_\omega N$ imply $X[N/z]=_\omega Y[N/z]$.
- If $P,Q$ are closed and $P M=_\omega Q M$ for **every** closed $M$, then $P=_\omega Q$. The arguments
  in this rule are not restricted to numerals.

## Depends on

- [β-reduction](../../beta-reduction-and-confluence/beta-reduction.md)
- [Head normal forms and solvable terms](../head-normal-forms-and-solvable-terms.md)
- [Omega](../../../../programming-language-semantics/omega-and-normalization-examples/omega-2.md)

## Proof depends on

None.

## Sources

- B. Intrigila and R. Statman, “Solution of a Problem of Barendregt on Sensible λ-Theories”, *Logical Methods in Computer Science* 2(4:5) (2006), [published text (arXiv:cs/0609080v2)](https://arxiv.org/pdf/cs/0609080v2), §2, Definition 2.1, and §3 following Proposition 3.4, pp. 2–4.
