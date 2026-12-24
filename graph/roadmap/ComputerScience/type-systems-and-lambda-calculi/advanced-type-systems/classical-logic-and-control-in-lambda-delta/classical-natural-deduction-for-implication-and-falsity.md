# Classical natural deduction for implication and falsity

Build formulas from propositional variables and $\bot$ using only $\to$. Write $\neg A$ for $A\to\bot$. A context $\Gamma$ is a finite set of assumptions $x:A$ with distinct labels. It can be empty, and different labels may carry the same formula. Write $\Gamma,x:A$ for extension by a fresh label $x$.

$\Gamma\vdash_{\mathrm{cl}} A$ means that there is a finite deduction of $A$ under $\Gamma$ using just these rules:

- **Assumption:** for $x:A$ in $\Gamma$, infer $\Gamma\vdash_{\mathrm{cl}} A$.
- **Implication introduction:** from $\Gamma,x:A\vdash_{\mathrm{cl}} B$, infer $\Gamma\vdash_{\mathrm{cl}} A\to B$, discharging $x$.
- **Implication elimination:** from $\Gamma\vdash_{\mathrm{cl}} A\to B$ and $\Gamma\vdash_{\mathrm{cl}} A$, infer $\Gamma\vdash_{\mathrm{cl}} B$.
- **Reductio ad absurdum:** from $\Gamma,k:\neg A\vdash_{\mathrm{cl}}\bot$, infer $\Gamma\vdash_{\mathrm{cl}} A$, discharging $k$. This is the discharging form of double-negation elimination. It allows any formula $A$, including $\bot$.

An assumption may go unused. Each discharge removes only the indicated label.

## Depends on

- [Implicational propositions](../../simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md): take $\bot$ as a distinguished atom alongside the variables.
- [Negation](../../../../Logic/propositional-logic/propositional-natural-deduction/propositions-and-theories/neg.md)

## Proof depends on

None.

## Sources

- J. Espírito Santo, [*A note on strong normalization in classical natural deduction*](https://arxiv.org/pdf/1606.06387v1), *Electronic Proceedings in Theoretical Computer Science* 213 (2016), §2, pp. 42–43, Figure 2 (formulas, contexts and inference rules, here written without proof terms), pp. 44–45 (reductio with conclusion $\bot$), and Definition 1 on p. 45 (restriction to implication and falsity).
- H. Eades and A. Stump, [*Hereditary Substitution for the λΔ-Calculus*](https://arxiv.org/pdf/1309.1256v1), *Electronic Proceedings in Theoretical Computer Science* 127 (2013), §2, p. 46, Figures 1 and 2 (finite contexts and the four rules with terms).
