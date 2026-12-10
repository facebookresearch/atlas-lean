# Superintuitionistic predicate logics

Let $\mathcal{L}$ be the set of formulas of the language of [$\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md) that do not contain $\top$: the formulas built from $\bot$ and the atomic formulas $P(x_1, \dots, x_n)$, where $P$ is one of countably many $n$-ary predicate letters for each $n \geq 0$ and $x_1, \dots, x_n$ are among countably many individual variables, by $\wedge$, $\vee$, $\to$, $\forall$ and $\exists$. A *superintuitionistic predicate logic* is a set $L \subseteq \mathcal{L}$ that contains every formula of $\mathcal{L}$ in $\mathbf{QInt}$ and is closed under modus ponens, substitution and generalization. For a superintuitionistic predicate logic $L$ and a set $\Gamma \subseteq \mathcal{L}$, $L + \Gamma$ is the smallest superintuitionistic predicate logic that contains $L \cup \Gamma$, and $L + \varphi$ is $L + \{\varphi\}$.

## Remarks

The source defines: "We assume that the intuitionistic predicate language $\mathcal{L}$ contains countably many individual variables, countably many predicate letters of every arity, the constant $\bot$, the binary connectives $\wedge$, $\vee$, $\to$, the quantifier symbols $\forall$ and $\exists$." (p. 2); and "The intuitionistic predicate logic $\mathbf{QInt}$ is the set of $\mathcal{L}$-formulas valid on every intuitionistic Kripke frame; it can also be defined through a Hilbert-style calculus with a finite set of axioms [8, 40]. A *superintuitionistic predicate logic* is a set of $\mathcal{L}$-formulas that includes $\mathbf{QInt}$ and is closed under Modus Ponens, Substitution, and Generalization. If $L$ is a superintuitionistic predicate logic and $\Gamma$ is a set of $\mathcal{L}$-formulas, then $L + \Gamma$ denotes the smallest superintuitionistic logic containing $L \cup \Gamma$. For a formula $\varphi$, we write $L + \varphi$ rather than $L + \{\varphi\}$." (p. 3).

## Depends on

- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page numbers are those of arXiv:2505.00531v2: Section 2, pp. 2–3 (the language $\mathcal{L}$, $\mathbf{QInt}$ and superintuitionistic predicate logics).
