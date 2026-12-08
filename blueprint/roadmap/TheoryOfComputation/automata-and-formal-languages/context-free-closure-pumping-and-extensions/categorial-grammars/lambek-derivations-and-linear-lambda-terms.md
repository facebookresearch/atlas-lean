# Derivations of categorial calculi and linear lambda terms

In type-logical grammar, the meaning of an expression is read off from the derivation that shows it well formed. Under the Curry–Howard correspondence, derivations of the implicational fragment of the commutative Lambek calculus $\mathrm{LP}$ correspond to linear lambda terms, and derivations of the implicational fragments of the directional calculi are interpreted through such terms. Compositionality then holds in a purely deductive form.

**Terms and constructions.** Fix a set of semantic types closed under $\to$ and $\times$. Typed lambda terms are built from variables of each type by application $t(u)$, abstraction $\lambda x.t$, pairing $\langle t, u\rangle$ and projections $(t)_0, (t)_1$. Let $\Lambda(\mathrm{LP})$ be the largest set $\Theta$ of terms in which:

1. every subterm of each $t \in \Theta$ contains a free variable;
2. no subterm of $t \in \Theta$ contains more than one free occurrence of the same variable;
3. every occurrence of $\lambda$ in $t \in \Theta$ binds a variable within its scope.

In the implicational fragment the types use only $\to$, and the terms use only variables, application and abstraction (no pairing or projections). A term $t$ of type $B$ in $\Lambda(\mathrm{LP})$ is a *construction* of the sequent $A_1, \dots, A_n \Rightarrow B$ if its free variable occurrences are exactly $x_1^{A_1}, \dots, x_n^{A_n}$.

**Theorem (implicational fragment).** For the implicational fragment of $\mathrm{LP}$, the Lambek calculus with permutation, every derivation of a sequent $A_1, \dots, A_n \Rightarrow B$ yields a construction $t^B \in \Lambda(\mathrm{LP})$ of it. Conversely, every construction of the sequent arises from some derivation. The term is computed by the rules: axiom $x : A \Rightarrow x : A$; left implication substitutes an application, $u[y(t)/x]$; right implication abstracts, $\lambda x.t$; cut substitutes, $u[t/x]$; permutation leaves the term unchanged.

**Other implicational fragments.** In $\mathrm{NL}$ the antecedent is a nonempty binary tree of types: neither permutation nor reassociation is a structural rule. Adding reassociation gives $\mathrm{L}$ (nonempty sequences); adding exchange at each binary node instead gives $\mathrm{NLP}$ (bracketed antecedents with unordered siblings). Adding both structural rules gives $\mathrm{LP}$. In each case map syntactic types to semantic types by $t(A/B) = t(B\backslash A) = t(B) \to t(A)$. The rules for $/$ and $\backslash$ receive application and abstraction exactly as the implication rules above, and structural rules leave terms unchanged. Every derivation of $A_1, \dots, A_n \Rightarrow B$ in these fragments thus yields a construction in $\Lambda(\mathrm{LP})$ of $t(A_1), \dots, t(A_n) \Rightarrow t(B)$, which computes the meaning of the conclusion from the meanings of the premises. The converse fails for these calculi: the more discriminating the calculus, the fewer constructions arise from its derivations.

**Product.** The term assignment extends to $\bullet$ by $t(A \bullet B) = t(A) \times t(B)$, with pairing for the right rule and projections for the left rule. The resulting terms are typed lambda terms, but they need not lie in $\Lambda(\mathrm{LP})$. For example, from $x : A, y : B \Rightarrow \langle x, y\rangle : A \bullet B$, the left product rule gives $z : A \bullet B \Rightarrow \langle (z)_0, (z)_1\rangle : A \bullet B$, in which $z$ occurs free twice, against condition 2. For derivations that use the product, the requirement that each resource be used exactly once needs a refined notion for the variables bound by a use of $\bullet$; condition 2 does not express it.

**Example.** The sequent $np, (np\backslash s)/np, np \Rightarrow s$ (subject, transitive verb, object) has a derivation whose term is $v(o)(s')$, where $v$, $o$ and $s'$ are the variables for verb, object and subject. Each variable occurs exactly once, as condition 2 and linearity require.

## Depends on

- [Derivability in the Lambek calculus](../../../np-hard-problems-beyond-graphs/automata-grammars-and-program-schemes/lambek-calculus-derivability/derivable.md)
- [Intrinsically typed terms of the simply typed lambda calculus](../../../../ComputerScience/programming-languages/simply-typed-lambda-calculus-and-nbe/simply-typed-lambda-calculus/tm.md)

## Proof depends on

- [Curry–Howard correspondence for implicational logic](../../../../ComputerScience/programming-languages/simply-typed-lambda-calculus-and-nbe/curry-howard-correspondence-for-the-simply-typed/curry-howard-correspondence-for-implicational-logic.md)
- [Derivability in the Lambek calculus](../../../np-hard-problems-beyond-graphs/automata-grammars-and-program-schemes/lambek-calculus-derivability/derivable.md)
- [Intrinsically typed terms of the simply typed lambda calculus](../../../../ComputerScience/programming-languages/simply-typed-lambda-calculus-and-nbe/simply-typed-lambda-calculus/tm.md)

## Expansion

Proof outline: (1) Derivation to term, for the implicational fragment of $\mathrm{LP}$: induction on the derivation, checking that each rule preserves conditions 1–3 and that the free occurrences are exactly the antecedent variables. Left implication substitutes $y(t)$ for the single free occurrence of $x$, cut merges disjoint sets of variables, and permutation reorders them. (2) In the converse direction use induction on the term, allowing cut to represent substitution when an application has a non-variable head. A cut-free proof gives a $\beta$-normal term; it need not give a nonnormal construction verbatim. For example, $(\lambda x.\,x(z))(y)$ and its normal form $y(z)$ compute the same reading but are different terms. (3) Directional fragments: forgetting the direction of $/$ and $\backslash$ maps each rule of the implicational fragments of $\mathrm{NL}$, $\mathrm{L}$ and $\mathrm{NLP}$ to a rule of the implicational fragment of $\mathrm{LP}$ with the same term operation, so (1) applies to the image derivation. (4) The product is excluded because the left product rule substitutes both projections of one variable, as in the example above.

## Sources

- M. Moortgat, "Categorial type logics", in J. van Benthem and A. ter Meulen (eds.), *Handbook of Logic and Language*, Elsevier and MIT Press, 1997, Chapter 2, 93–177, [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9); readable copy of the chapter: [CiteSeerX](https://citeseerx.ist.psu.edu/document?doi=05b69c5e97e77e6a07fe91b2b664fd9eccd69c2b&repid=rep1&type=pdf). Section 2, Definitions 2.2 and 2.5 (systems and structural choices); Section 3 ('The syntax–semantics interface: proofs and readings', including the remark that more discriminating systems derive fewer readings); Section 3.1: Definition 3.1 (typed lambda terms), Definition 3.2 (term assignment for LP), Definition 3.3 (Λ(LP)), Proposition 3.4 (correspondence between derivations of the implicational fragment of LP and Λ(LP) terms, credited to van Benthem 1987, Buszkowski 1987 and Wansing 1992) with the normalization remark following Definition 3.5, and its footnote 2 (the product needs an auxiliary notion of variables used exactly once, credited to Roorda 1991), equation (14) and Definition 3.8 (term assignment for NL, L and NLP).
