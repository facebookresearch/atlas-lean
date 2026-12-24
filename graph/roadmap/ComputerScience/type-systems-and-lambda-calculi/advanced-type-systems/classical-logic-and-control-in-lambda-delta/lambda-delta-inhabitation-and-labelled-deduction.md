# λΔ inhabitation and labelled classical deduction

Let $A$ be built from propositional variables and $\bot$ by implication, and let $\Gamma$ be a finite context of distinctly labelled assumptions of such formulas. In the simply typed λΔ-calculus, the typing rules are the proof-term presentation of classical natural deduction for this fragment:

$$
\text{There is a term }M\text{ with }\Gamma\vdash M:A
\quad\Longleftrightarrow\quad
\Gamma\vdash_{\mathrm{cl}} A.
$$

Read a typing derivation as a deduction by forgetting the terms but retaining the assumption labels. Conversely, read the deduction as a typing derivation by attaching terms to its inferences. With binder types implicit, the four pairs are:

- An assumption labelled $x$ has term $x$.
- Implication introduction discharging $x$ has term $\lambda x.\,P$ when the premise has term $P$.
- Implication elimination has term $P\,Q$ when $P$ proves the implication and $Q$ proves its antecedent.
- Reductio concluding $B$ has term $\Delta k.\,P$ when $P$ proves $\bot$ under the additional assumption $k:\neg B$, where $\neg B=B\to\bot$. The binder discharges $k$.

Both directions include the empty context.

## Depends on

- [The λΔ-calculus](the-lambda-delta-calculus.md)
- [Classical natural deduction for implication and falsity](classical-natural-deduction-for-implication-and-falsity.md)

## Proof depends on

None.

## Sources

- J. Espírito Santo, [*A note on strong normalization in classical natural deduction*](https://arxiv.org/pdf/1606.06387v1), *Electronic Proceedings in Theoretical Computer Science* 213 (2016), §§1–2, pp. 42–43, Figure 2 (the proof terms and their inference rules), and Definition 1(1) and (3), p. 45 (classical natural deduction and its small λΔ system).
- H. Eades and A. Stump, [*Hereditary Substitution for the λΔ-Calculus*](https://arxiv.org/pdf/1309.1256v1), *Electronic Proceedings in Theoretical Computer Science* 127 (2013), §2, p. 46, Figures 1 and 2 (syntax and typing, including the term in the premise of implication introduction).
- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998, §8.1, Definition 8.1.2 and Proposition 8.1.3 (classical logic with double-negation elimination), and §8.3, Proposition 8.3.4 (the two directions with sets of hypotheses) (not read; unverified).
