# Logic programs as argumentation: stable models and the well-founded model

A logic program can be read as a generator of arguments: an argument for an atom is a set of negative assumptions from which the program derives it, and an argument attacks every argument that assumes the negation of its conclusion.

Under this reading the main semantics of logic programming become argumentation semantics: stable models are stable extensions and the well-founded model is the grounded extension.

**Programs and arguments.** A logic program $P$ is a first-order normal program: a finite set of clauses $b_0\leftarrow b_1,\dots,b_m,\neg b_{m+1},\dots,\neg b_{m+n}$ whose atoms $b_i$ may contain variables; $G_P$ is the set of its ground instances over the Herbrand universe, which may be infinite, $h^{*}$ is the complementary literal of $h$, and $\neg M=\{\neg b : b\in M\}$. For a **finite** set $K$ of ground negative literals, a ground atom $k$ is a *defeasible consequence* of $P,K$ if there is a finite sequence of ground atoms ending in $k$ each of which is either a fact of $G_P$ or the head of a clause of $G_P$ whose positive body atoms occur earlier in the sequence and whose negative body literals lie in $K$; $K$ is then a *support* for $k$. The definition does not require the support to be inclusion-minimal. Even when $G_P$ is infinite, each candidate support and the derivation witnessing it are finite. The framework $\mathrm{AF}(P)=(\mathrm{AR},\mathit{attacks})$ has

- $\mathrm{AR}=\{(K,k) : K \text{ a support for } k\}\cup\{(\{\neg k\},\neg k) : k \text{ a ground atom}\}$,
- $(K,h)$ attacks $(K',h')$ iff $h^{*}\in K'$.

**Stable models.** A Herbrand interpretation $M$ (a set of ground atoms) is a *stable model* of $P$ iff $M$ is the least Herbrand model of the program obtained from $G_P$ by deleting every clause with a negative literal $\neg b$, $b\in M$, in its body and deleting all negative literals from the remaining clauses. Write $C_M$ for the set of ground atoms not in $M$.

**Theorem.**

1. $M$ is a stable model of $P$ iff there is a stable extension $E$ of $\mathrm{AF}(P)$ with $M\cup\neg C_M=\{k : (K,k)\in E \text{ for some } K\}$.
2. If $\mathrm{WFM}$ is the well-founded model of $P$ and $\mathrm{GE}$ the grounded extension of $\mathrm{AF}(P)$, then $\mathrm{WFM}=\{h : (K,h)\in\mathrm{GE} \text{ for some } K\}$.
3. In general the set $\mathrm{AR}$ of $\mathrm{AF}(P)$ is not decidable, so the stable, well-founded and preferred extension semantics of programs are in general incomputable.

Here the well-founded model is the least fixed point of $W_P(I)=\neg\,\mathrm{GUS}_P(I)\cup T_P(I)$ on partial interpretations $I$ (consistent sets of ground literals), where $T_P(I)$ is the set of heads of clauses of $G_P$ whose bodies are true in $I$ and $\mathrm{GUS}_P(I)$ is the greatest unfounded set with respect to $I$; a set $S$ of ground atoms is unfounded with respect to $I$ if every clause of $G_P$ with head in $S$ has a body false in $I$ or a positive body literal in $S$.

**Example and limits.** For a finite ground normal program the definition of stable models above is the [Gelfond–Lifschitz reduct](../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/reduct.md) definition of [stable models](../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/constraint-satisfaction-and-logic-problems/stable-model-existence/is-stable-model.md) used in the [logic-programs folder](../../../../Logic/propositional-logic/logic-programs/README.md). The program $p\leftarrow\neg p$ has [no stable model](../../../../Logic/propositional-logic/logic-programs/programs-with-no-stable-model-or-two-stable-models.md), and its framework is of the kind whose empty preferred extension is not stable. Reading negation as *finite* failure instead (one argument per ground clause) yields a framework whose stable extensions correspond in the same way to the models of Clark's completion and whose grounded extension gives Fitting's model.

## Depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [Stable models of disjunctive programs with function symbols](../../../databases-and-information-retrieval/datalog-and-logical-databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/part-02/stable-models-of-disjunctive-programs.md)

## Proof depends on

- [Abstract argumentation frameworks and admissible sets](abstract-argumentation-framework.md)
- [Every argumentation framework has a preferred extension; stable extensions are preferred](existence-of-preferred-extensions.md)
- [The grounded extension is the least complete extension](grounded-extension-is-the-least-complete-extension.md)
- [Stable models of disjunctive programs with function symbols](../../../databases-and-information-retrieval/datalog-and-logical-databases/datalog/answer-set-programming/answer-set-programs-with-function-symbols/part-02/stable-models-of-disjunctive-programs.md)

## Expansion

Part 1 follows in the source from Lemma 14 (characterization of stable extensions, on the local preferred-extension page) by taking E to be the arguments whose supports lie in not-C_M. Part 2 is proved in the source's Appendix B and part 3 from the undecidability of computed answers of definite programs (Lemma 51, citing Lloyd's Theorem 9.6). The stable-model prerequisite covers function symbols: the ground program can be infinite, but the reduct of a normal program still has a least Herbrand model. The finite ground examples above are special cases. A good expansion adds pages for the well-founded model and unfounded sets, and for Clark's completion and Fitting's model as they apply to Dung's finite-failure framework (the existing [Clark completion page](../../../../Logic/propositional-logic/logic-programs/clark-completion-of-a-normal-program.md) treats finite ground normal programs).

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §4.3.1, p. 343: finite supports for defeasible consequence (not necessarily inclusion-minimal), the framework for negation as possibly infinite failure, Remark 48, the definition of stable models, Theorem 49 (p. 344); the definitions of unfounded sets and the operator $W_P$, Theorem 50 (p. 344, proved in Appendix B); Lemma 51 and Theorem 52 (p. 345); §4.3.2: the framework for negation as finite failure, Theorem 55 (Clark's completion) and Theorem 56 (Fitting's model); §2.3 footnote 7 (p ← not p).
