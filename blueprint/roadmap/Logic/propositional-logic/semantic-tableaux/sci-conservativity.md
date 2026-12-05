# SCI is conservative over classical propositional logic

Adding a name for propositional identity lets us ask new questions. It does not change which identity-free conclusions follow from identity-free premises.

**Theorem.** For any set $\Gamma$ of formulas and formula $A$ in the $\neg,\to$ language, $\Gamma\models_{\mathrm{SCI}}A$ if and only if $\Gamma\models_{\mathrm{CPL}}A$. With no premises, the identity-free formulas provable in SCI are exactly the classical tautologies. Expand classical abbreviations before applying the claim.

**From classical consequence to SCI consequence.** Fix an arbitrary SCI model and assignment $v$ designating $\Gamma$. Define $t:U\to\{0,1\}$ by $t(x)=1$ exactly when $x\in D$. Give each classical atom $p$ the bit $t(v(p))$. Induction on an identity-free formula $B$ shows that its Boolean value is $t(v(B))$: this is the assignment at an atom; negation flips the bit; implication returns $0$ exactly on input bits $(1,0)$. All premises are therefore classically true; classical consequence gives truth of $A$, hence $v(A)\in D$. The induction does **not** extend to $\equiv$: $t(x)=t(y)$ need not imply $x=y$.

**From SCI consequence to classical consequence.** Given a classical countervaluation, take $U=\{0,1\}$, $D=\{1\}$, ordinary Boolean negation and implication, and $e(x,y)=1$ for equal bits and $0$ otherwise. This is an SCI model. Keep the original bits on atoms. The same induction now leaves every identity-free value unchanged; all premises designate and the proposed conclusion does not. This lifts *every* classical countervaluation, not merely one selected example. Taking $\Gamma$ empty gives equivalence of validities. The [Hilbert soundness and completeness theorem](sci-hilbert.md) and classical completeness give the assertion about provability.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Truth-table consequence](../propositional-natural-deduction/bool-entails.md)
- [Hilbert derivability in SCI](sci-hilbert.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)
- [Truth-table evaluation](../propositional-natural-deduction/eval-bool.md)
- [Hilbert soundness and completeness for SCI](sci-hilbert.md)
- [Classical completeness for truth tables](../propositional-natural-deduction/derivable-in-cpl-iff.md)

## Sources

- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2, Fact 2 (classical formulas) and Theorem 2 (soundness and completeness).
- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, clauses (1)–(3) and the singleton-status-class observation. The two directions above give the semantic consequence version directly.
