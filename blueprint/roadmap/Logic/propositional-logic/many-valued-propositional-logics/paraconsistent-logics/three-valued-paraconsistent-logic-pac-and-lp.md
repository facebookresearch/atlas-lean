# The three-valued paraconsistent logics Pac, LP and LFI1

The simplest paraconsistent logics are three-valued: besides "true" and "false" there is a middle value, read as "both true and false", and it is designated, so a formula and its negation can both hold without everything holding.

The logic Pac gives the positive connectives their classical behaviour and lets negation fix the middle value; Priest's logic of paradox LP is its implication-free fragment.

**The matrix of Pac.** Truth values are $1,\tfrac12,0$, ordered $0<\tfrac12<1$, with designated values $1$ and $\tfrac12$. For a valuation $v$ of the propositional variables:

- $v(A\wedge B)=\min(v(A),v(B))$ and $v(A\vee B)=\max(v(A),v(B))$;
- $v(\neg A)=1-v(A)$, so $\neg 1=0$, $\neg\tfrac12=\tfrac12$, $\neg 0=1$;
- $v(A\to B)=v(B)$ if $v(A)\in\{1,\tfrac12\}$, and $v(A\to B)=1$ if $v(A)=0$.

$\Gamma\models_{\mathrm{Pac}}A$ iff every valuation giving every member of $\Gamma$ a designated value gives $A$ a designated value. **LP** is the fragment of Pac in $\neg,\wedge,\vee$.

**Properties of Pac.** Recall that a logic is *finitely trivializable* if some finite theory entails every formula, and that a *bottom particle* is a formula from which every formula follows.

- Pac is not explosive, hence paraconsistent: for no $A$ does $A,\neg A\models_{\mathrm{Pac}}B$ hold for all $B$ (take the value $\tfrac12$ throughout).
- Its matrices validate all of positive classical logic.
- No connective with classical negation's properties is definable, since every Pac truth function returns $\tfrac12$ on inputs that are all $\tfrac12$; consequently Pac has no bottom particle and no finite trivial theory, so it is not finitely trivializable and not a logic of formal inconsistency.

**J3 and LFI1.** Adding to Pac either a strong negation $\sim$ (with $\sim1=0$, $\sim\tfrac12=0$, $\sim0=1$) or a falsum constant gives the logic J3 of D'Ottaviano and da Costa, a conservative extension of Pac. Presented instead with a consistency connective $\circ$ (with $\circ1=1$, $\circ\tfrac12=0$, $\circ0=1$), it is called LFI1; it is a logic of formal inconsistency in which $\circ A$ expresses the consistency of $A$, since $\circ A,A,\neg A$ never all receive designated values.

**Example: disjunctive syllogism fails.** With $v(A)=\tfrac12$ and $v(B)=0$, both $A$ and $\neg A\vee B$ take the designated value $\tfrac12$ while $B$ takes $0$, so $A,\neg A\vee B\not\models B$ in LP and Pac. More generally, disjunctive syllogism cannot hold in any paraconsistent extension of positive classical or intuitionistic logic, since from $\neg A\vdash\neg A\vee B$ it would give $A,\neg A\vdash B$.

## Depends on

- [Paraconsistent logic](paraconsistent-logic.md)
- [Logics of formal inconsistency](logics-of-formal-inconsistency.md)
- [C-systems based on a logic](c-systems-based-on-a-logic.md)
- [Bottom particles make paraconsistent logics LFIs](bottom-particles-make-paraconsistent-logics-lfis.md)

## Proof depends on

None.

## Sources

- W. A. Carnielli and J. Marcos, "A taxonomy of C-systems", in W. A. Carnielli, M. E. Coniglio and I. M. L. D'Ottaviano (eds.), *Paraconsistency: The Logical Way to the Inconsistent* (Proceedings of the World Congress held in São Paulo), Marcel Dekker, 2002, doi:[10.1201/9780203910139-3](https://doi.org/10.1201/9780203910139-3); authors' copy [source text](https://www.math.tecnico.ulisboa.pt/~jmarcos/Thesis/10.pdf), §2.3 (finitely trivializable logics D7; bottom particles D8), §2.4 (matrices of Pac with designated values 1 and ½; Pac is non-explosive, validates positive classical logic, defines no classical negation, has no bottom particle and is not finitely trivializable; footnote 9: Priest's LP is the implicationless fragment of Pac; J3 with strong negation, ∇ and the consistency connective ◦, renamed LFI1; J3 and LFI1 are LFIs and conservatively extend Pac), §3.3 (Theorem 3.19: disjunctive syllogism fails in any paraconsistent extension of positive classical or intuitionistic logic).
