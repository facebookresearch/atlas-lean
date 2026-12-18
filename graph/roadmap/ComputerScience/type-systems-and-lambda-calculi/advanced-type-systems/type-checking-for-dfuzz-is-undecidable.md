# Type checking for DFuzz is undecidable

For DFuzz, a linear indexed type system for differential privacy, consider the rules in §2 of Azevedo de Amorim, Gaboardi, Gallego Arias and Hsu. Given a variable environment $\Gamma$, a term $e$ and a proposed type $\sigma$, it is undecidable whether there is a derivation of

$$
\emptyset;\top\mid\Gamma\vdash e:\sigma.
$$

Here the index environment is empty and there are no initial constraints. The input includes the sensitivity annotations in $\Gamma$; the question is not how to infer them. In the input syntax, real term literals in $e$ are natural numbers, while sensitivity constants in $\Gamma$, $e$ or $\sigma$ belong to $\mathbb N\cup\{\infty\}$. The polynomial indices in the proof of Theorem 10 use only natural number coefficients.

Fix a computable encoding of these finite syntax triples $(\Gamma,e,\sigma)$ by natural numbers, with a total computable decoder that inverts the encoding on its image and reports failure elsewhere. The decision predicate is on $\mathbb N$ itself: it rejects invalid codes and accepts a valid code exactly when the displayed judgment is derivable for the decoded triple. Undecidability means failure of [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) for this predicate.

**DFuzz.** This extension of PCF uses the linear function type $!_R\sigma\multimap\tau$ to record an input sensitivity $R$ (Figures 1–3). A size $S$ is zero, a size variable or a successor. Sensitivity expressions allow sizes, sensitivity variables, constants in $\mathbb R_{\ge 0}\cup\{\infty\}$, sums and products. Variables of kind $\mathrm n$ range over $\mathbb N$ and those of kind $\mathrm r$ over $\mathbb R_{\ge 0}\cup\{\infty\}$. The types include singleton types $\mathbb N[S]$ and $\mathbb R[R]$ and quantified types $\forall i:\kappa.\,\sigma$ for either kind $\kappa$. Terms include index abstraction $\Lambda i:\kappa.\,e$ and index application $e[R]$.

In a judgment $\phi;\Phi\mid\Gamma\vdash e:\sigma$, $\phi$ assigns kinds to index variables and $\Gamma$ assigns types and sensitivities to term variables. A match on a term of type $\mathbb N[S]$ adds $S=0$ to $\Phi$ in the zero branch and $S=i+1$ with a fresh size variable $i$ in the successor branch. Subtyping tests an index inequality under every valuation of $\phi$ satisfying $\Phi$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Pointwise dominance of polynomials over the natural numbers is undecidable](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/polynomial-dominance-over-the-natural-numbers.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. The authors also report undecidability for the extension EDFuzz (§8, opening paragraph). Their type checker for EDFuzz assumes an oracle for subtyping (§5, opening paragraph).

## Sources

- A. Azevedo de Amorim, M. Gaboardi, E. J. Gallego Arias and J. Hsu, *Really Natural Linear Indexed Type Checking*, [IFL 2014](https://doi.org/10.1145/2746325.2746335) (not read; unverified). The version read is [arXiv:1503.04522v1](https://arxiv.org/pdf/1503.04522v1), 2015: §2, Figures 1–3 for the system; §3.1 for the checking question and §5, Definition 4 for its formulation in EDFuzz; §7, Theorem 10 and its proof for DFuzz and the use of Lemma 9; §§5 and 8 for the remarks.
- M. Gaboardi, A. Haeberlen, J. Hsu, A. Narayan and B. C. Pierce, [*Linear dependent types for differential privacy*](https://doi.org/10.1145/2429069.2429113), POPL 2013, pp. 357–370 (not read; unverified). The attribution of the original DFuzz system follows §2 and reference [10] of arXiv:1503.04522v1. The rules here are those of that version, including the change to environment subtyping in §2.3.
