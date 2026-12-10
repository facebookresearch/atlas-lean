# Derivability adjustment: classical logic inside the basic logic of formal inconsistency

The basic logic of (in)consistency keeps all of positive classical logic, weakens negation so that contradictions do not explode, and adds one rule: a contradiction about a formula declared consistent does explode. Its main theorem says that nothing classical has been lost: every classical inference becomes valid once finitely many consistency assumptions are added.

The logic is given by axioms and rules, not by truth tables.

**The calculi.** Formulas are built from propositional variables by $\wedge,\vee,\to,\neg$ and, for bC, a unary consistency connective $\circ$. $\mathrm{C_{min}}$ is given by modus ponens and the axiom schemas

- (Min1) $A\to(B\to A)$
- (Min2) $(A\to B)\to((A\to(B\to C))\to(A\to C))$
- (Min3) $A\to(B\to(A\wedge B))$; (Min4) $(A\wedge B)\to A$; (Min5) $(A\wedge B)\to B$
- (Min6) $A\to(A\vee B)$; (Min7) $B\to(A\vee B)$
- (Min8) $(A\to C)\to((B\to C)\to((A\vee B)\to C))$
- (Min9) $A\vee(A\to B)$; (Min10) $A\vee\neg A$; (Min11) $\neg\neg A\to A$.

Adding the schema (tPS) $A\to(\neg A\to B)$ gives a sound and complete axiomatization of classical propositional logic CPL. The logic **bC** is $\mathrm{C_{min}}$ together with the rule

$$
\text{(bc1)}\qquad \circ A,\;A,\;\neg A\;\vdash_{\mathrm{bC}}\;B .
$$

So bC is a logic of formal inconsistency and a C-system based on CPL; $\sim A:=\neg A\wedge\circ A$ is a strong negation and $A\wedge\sim A$ a bottom particle.

**Theorem (derivability adjustment).** For every set $\Gamma$ of formulas and formula $A$ of the language of CPL,

$$
\Gamma\vdash_{\mathrm{CPL}}A \iff \circ(\Delta),\Gamma\vdash_{\mathrm{bC}}A \text{ for some finite set } \Delta \text{ of formulas},
$$

where $\circ(\Delta)=\{\circ B : B\in\Delta\}$. The source's proof replays a CPL derivation in bC, replacing each use of (tPS) by (bc1) with the consistency of the relevant antecedent as a new assumption.

**Related facts.**

- (tPS) is not provable in $\mathrm{C_{min}}$, so explosion fails there; bC is a conservative extension of $\mathrm{C_{min}}$.
- bC has negated theorems (for example $\neg\bot$ for a bottom particle $\bot$), but no theorem of the form $\circ A$.
- Disjunctive syllogism $A,\neg A\vee B\vdash B$ fails in every paraconsistent extension of positive classical logic, bC included, and full contraposition $(A\to B)\vdash(\neg B\to\neg A)$ cannot hold unrestrictedly in any paraconsistent extension of bC: added to bC it would collapse the logic into CPL.

**Limits.** In bC the connectives are weak and not interdefinable as in CPL: $(\neg A\to B)\vdash(A\vee B)$ holds, but $(A\vee B)\vdash(\neg A\to B)$ fails, and of the De Morgan rules $\neg(A\wedge B)\vdash(\neg A\vee\neg B)$, $(\neg A\vee\neg B)\vdash\neg(A\wedge B)$, $\neg(\neg A\vee\neg B)\vdash(A\wedge B)$ and $(A\wedge B)\vdash\neg(\neg A\vee\neg B)$ none holds in bC. Stronger LFIs restore some of them: the three-valued LFI1 extends bC and validates every one of the twelve rules (i)–(xii) listed in the source's Theorem 3.18 except (ii) $(A\vee B)\vdash(\neg A\to B)$ and (vi) $\neg(A\wedge\neg B)\vdash(A\to B)$; in particular it validates all four De Morgan rules above.

## Depends on

- [Paraconsistent logic](paraconsistent-logic.md)
- [Logics of formal inconsistency](logics-of-formal-inconsistency.md)
- [C-systems based on a logic](c-systems-based-on-a-logic.md)
- [Bottom particles make paraconsistent logics LFIs](bottom-particles-make-paraconsistent-logics-lfis.md)

## Proof depends on

- [Paraconsistent logic](paraconsistent-logic.md)
- [Logics of formal inconsistency](logics-of-formal-inconsistency.md)
- [C-systems based on a logic](c-systems-based-on-a-logic.md)
- [Bottom particles make paraconsistent logics LFIs](bottom-particles-make-paraconsistent-logics-lfis.md)

## Expansion

The proof uses the Hilbert-style axiomatization of CPL by Min1–Min11 plus tPS with modus ponens, with negation primitive (the source's Theorem 3.9, which it quotes as well known). A good expansion adds a page stating that this system is sound and complete for the classical truth tables, citing a textbook that proves it, and lists it here as a proof prerequisite.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §3.1 (axioms Min1–Min11 of $\mathrm{C_{min}}$; Theorem 3.2: tPS not provable; Theorem 3.9: Min1–Min11 plus tPS axiomatize CPL), §3.2 (rule bc1 and the logic bC; bC is an LFI and a C-system based on CPL; strong negation and bottom particle; Theorem 3.10; Theorem 3.11, the derivability adjustment, with its proof; Theorem 3.12, conservativity over $\mathrm{C_{min}}$), §3.3 (Theorem 3.18: of its twelve rules (i)–(xii), (i) holds in bC and (ii)–(xii) fail, of which items (i), (ii) and (ix)–(xii) are stated here; and the remark after it that LFI1 extends bC and validates all twelve rules except (ii) and (vi); Theorem 3.19, disjunctive syllogism; Theorem 3.20, contraposition).
