# Gottlob: complexity of default and autoepistemic reasoning

For propositional default logic and autoepistemic logic, deciding whether a theory has an extension, respectively a stable expansion, and brave reasoning are Sigma2p-complete, while cautious reasoning is Pi2p-complete.

**Theorem (Gottlob, 1992).** Consider finite propositional theories of the following two logics, with formulas encoded as strings:

- Reiter's default logic: a default theory $(D, W)$ with $W$ a finite set of formulas and $D$ a finite set of defaults $\frac{\alpha : \beta_1, \dots, \beta_n}{\gamma}$, whose *extensions* are the fixpoints $E = \Gamma(E)$ of Reiter's operator;
- Moore's autoepistemic logic: a finite set $T$ of formulas of propositional modal logic with the operator $L$, whose *stable expansions* are the sets $E$ with $E = \{\varphi : T \cup \{L\psi : \psi \in E\} \cup \{\neg L\psi : \psi \notin E\} \models \varphi\}$, $\models$ being propositional consequence with modal atoms $L\psi$ treated as propositional atoms.

For each logic consider (1) deciding whether the theory has at least one extension (stable expansion); (2) deciding, for a given formula $\varphi$, whether $\varphi$ belongs to at least one of them (brave reasoning); (3) deciding whether $\varphi$ belongs to all of them (cautious reasoning, true by convention when there is none). Then problems 1 and 2 are $\Sigma_2^p$-complete and problem 3 is $\Pi_2^p$-complete, for both logics. Gottlob obtains the same classification for the nonmonotonic logics of McDermott and Doyle and of Marek and Truszczyński under the precise operators defined in the paper, which are not restated here.

## Expansion

Membership: an extension is determined by its set of generating defaults $G \subseteq D$, as $E = \mathrm{Th}(W \cup \{\gamma : \frac{\alpha : \bar\beta}{\gamma} \in G\})$; one guesses $G$ and checks, with polynomially many calls to a satisfiability oracle, that rebuilding the stages of Reiter's construction relative to $E$ applies exactly the defaults of $G$. A stable expansion is determined by which modal atoms $L\psi$ of $T$ it makes true, which is likewise guessed and verified. Hardness reduces $\exists X \forall Y\, \varphi$. Normal guessing defaults $\frac{: x}{x}$ and $\frac{: \neg x}{\neg x}$ alone do not suffice, since every normal theory has an extension; one adds the non-normal killing default $\frac{: \neg \varphi}{\bot}$. With $W = \emptyset$, the candidate extensions are $\mathrm{Th}(\sigma)$ for complete assignments $\sigma$ to $X$; the killing default applies exactly when $\neg\varphi$ is consistent with $\sigma$, that is, when some $Y$-assignment falsifies $\varphi$, and then $\Gamma$ produces an inconsistent set different from $\mathrm{Th}(\sigma)$, while the inconsistent set itself is not an extension because $W$ is consistent. Hence extensions exist iff the formula is valid; brave and cautious reasoning are handled by adding a fresh atom. Autoepistemic logic is treated by an analogous modal encoding.

Key unstated prerequisites needed before this node is ready for formalization:

- Reiter's operator, extensions and their generating defaults.
- Moore's stable expansions of autoepistemic theories and their determination by the truth of modal atoms.
- $\exists\forall$ quantified Boolean formulas and the killing-default gadget.

## Depends on

- [The class $\Sigma_k^p$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Proof depends on

- [Reiter: extensions of default theories and existence for normal defaults](reiter-default-logic-extensions.md)
- [The class $\Sigma_k^p$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sigma-k.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)

## Sources

- G. Gottlob, "Complexity results for nonmonotonic logics", Journal of Logic and Computation 2(3) (1992), pp. 397–425, [doi:10.1093/logcom/2.3.397](https://doi.org/10.1093/logcom/2.3.397) (the completeness results for existence, brave and cautious reasoning stated in the abstract).
