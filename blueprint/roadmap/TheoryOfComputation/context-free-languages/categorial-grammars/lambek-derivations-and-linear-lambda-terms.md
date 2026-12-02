# Derivations of categorial calculi and linear lambda terms

In type-logical grammar, the meaning of an expression is read off from the derivation that shows it well formed. Under the Curry–Howard correspondence, derivations of the commutative Lambek calculus $\mathrm{LP}$ correspond to linear lambda terms, and derivations of the directional calculi are interpreted through $\mathrm{LP}$ terms. Compositionality then holds in a purely deductive form.

**Terms and constructions.** Fix a set of semantic types closed under $\to$ and $\times$. Typed lambda terms are built from variables of each type by application $t(u)$, abstraction $\lambda x.t$, pairing $\langle t, u\rangle$ and projections $(t)_0, (t)_1$. Let $\Lambda(\mathrm{LP})$ be the largest set $\Theta$ of terms in which:

1. every subterm of each $t \in \Theta$ contains a free variable;
2. no subterm of $t \in \Theta$ contains more than one free occurrence of the same variable;
3. every occurrence of $\lambda$ in $t \in \Theta$ binds a variable within its scope.

A term $t$ of type $B$ in $\Lambda(\mathrm{LP})$ is a *construction* of the sequent $A_1, \dots, A_n \Rightarrow B$ if its free variable occurrences are exactly $x_1^{A_1}, \dots, x_n^{A_n}$.

**Theorem (implicational fragment).** For the implicational fragment of $\mathrm{LP}$, the Lambek calculus with permutation, every derivation of a sequent $A_1, \dots, A_n \Rightarrow B$ yields a construction $t^B \in \Lambda(\mathrm{LP})$ of it. Conversely, every construction of the sequent arises from some derivation. The term is computed by the rules: axiom $x : A \Rightarrow x : A$; left implication substitutes an application, $u[y(t)/x]$; right implication abstracts, $\lambda x.t$; cut substitutes, $u[t/x]$; permutation leaves the term unchanged.

**Directional calculi.** For the non-commutative calculi $\mathrm{NL}$, $\mathrm{L}$ and $\mathrm{NLP}$, map syntactic types to semantic types by $t(A/B) = t(B\backslash A) = t(B) \to t(A)$ and $t(A \bullet B) = t(A) \times t(B)$. The rules for $/$ and $\backslash$ receive application and abstraction exactly as above, the rules for $\bullet$ receive pairing and projection, and structural rules leave terms unchanged. Every derivation in these calculi thus yields an $\Lambda(\mathrm{LP})$ term computing the meaning of the conclusion from the meanings of its premises.

**Example.** The sequent $np, (np\backslash s)/np, np \Rightarrow s$ (subject, transitive verb, object) has a derivation whose term is $v(o)(s')$, where $v$, $o$ and $s'$ are the variables for verb, object and subject. Each variable occurs exactly once, as condition 2 and linearity require.

## Depends on

- [Lambek grammars generate only context-free languages](lambek-grammars-generate-context-free-languages.md)
- [Intrinsically typed terms of the simply typed lambda calculus](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus/tm.md)

## Proof depends on

- [Curry–Howard correspondence for implicational logic](../../../ComputerScience/type-systems-and-lambda-calculi/curry-howard-correspondence-for-implicational-logic.md)
- [Lambek grammars generate only context-free languages](lambek-grammars-generate-context-free-languages.md)
- [Intrinsically typed terms of the simply typed lambda calculus](../../../ComputerScience/type-systems-and-lambda-calculi/simply-typed-lambda-calculus/tm.md)

## Expansion

Proof outline: (1) Derivation to term: induction on the derivation, checking that each rule preserves conditions 1–3 and that the free occurrences are exactly the antecedent variables. Left implication substitutes y(t) for the single free x, cut merges disjoint variable sets, and permutation reorders. (2) Term to derivation: induction on the construction, building a cut-free derivation, for example by translating β-normal linear terms to natural-deduction proofs and then to sequents. (3) The product needs an extra 'used exactly once' notion for projection pairs (Roorda 1991), which is why the theorem is stated for the implicational fragment, following the source's footnote.

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9). Section 3 ('The syntax–semantics interface: proofs and readings'), Section 3.1: Definition 3.1 (typed lambda terms), Definition 3.2 (term assignment for LP), Definition 3.3 (Λ(LP)), Proposition 3.4 (correspondence between LP proofs and Λ(LP) terms, credited to van Benthem 1987, Buszkowski 1987 and Wansing 1992), equation (14) and Definition 3.8 (term assignment for NL, L, NLP).
