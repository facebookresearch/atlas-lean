# The calculus of a tag system and a word

Fix a finite signature $\Sigma \supseteq \{\to\}$, a [$\Sigma$-calculus](../propositional-calculi-with-modus-ponens-and.md) $P_0$, a [tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md) $T$ over the alphabet $\mathcal{A} = \{a_1, \dots, a_m\}$ that deletes $d$ letters at each step, as on the page [Halting of a tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/halting-of-a-tag-system.md), whose appendants $\omega_1, \dots, \omega_m$ of the letters $a_1, \dots, a_m$ are nonempty words, and a nonempty word $\omega$ over $\mathcal{A}$. Fix a propositional variable $x^0$ that does not occur in the axioms of $P_0$, and propositional variables $y$, $z$ and $u$. The page assumes that $x^0$, $y$, $z$ and $u$ are four distinct variables.

The *code* of the letter $a_i$ is the $\{\to\}$-formula

$$
\overline{a_i} := \ell_i \to (x^0 \to (x^0 \to x^0)), \qquad \text{where } \ell_1 := x^0 \to x^0 \text{ and } \ell_{j+1} := \ell_j \to x^0,
$$

so that $\ell_i$ has $i + 1$ occurrences of $x^0$. For formulas $B$ and $C$, $B \vee C$ abbreviates $(B \to C) \to C$. For a nonempty word $c_1 \cdots c_k$ each of whose letters is a letter of $\mathcal{A}$ or a propositional variable, put $\bar c := \overline{a_i}$ if $c = a_i$ and $\bar c := c$ if $c$ is a variable, and

$$
\overrightarrow{c_1 \cdots c_k} := \bar c_1 \vee (\bar c_2 \vee \cdots \vee (\bar c_{k-1} \vee \bar c_k)), \qquad \overleftarrow{c_1 \cdots c_k} := ((\bar c_1 \vee \bar c_2) \vee \cdots \vee \bar c_{k-1}) \vee \bar c_k,
$$

both of which are $\bar c_1$ when $k = 1$. Let $\rhd := ((x^0 \to x^0) \to x^0) \to x^0$. The calculus $P_{T,\omega,P_0}$ is the $\Sigma$-calculus whose axioms are the following formulas:

- $(\mathrm{W}_\omega)$: $\rhd \to \overrightarrow{\omega}$;
- $(\mathrm{T}_1)$: $(\rhd \to \overrightarrow{a_i \alpha y}) \to (\rhd \to \overrightarrow{y \omega_i})$, for every word $\alpha$ over $\mathcal{A}$ with $|\alpha| = d - 1$ and every $1 \leq i \leq m$;
- $(\mathrm{T}_2)$: $(\rhd \to \overrightarrow{a_i \alpha}) \to (\rhd \to \overrightarrow{\omega_i})$, for every word $\alpha$ over $\mathcal{A}$ with $|\alpha| = d - 1$ and every $1 \leq i \leq m$;
- $(\mathrm{H})$: $(\rhd \to \overrightarrow{\alpha}) \to A$, for every word $\alpha$ over $\mathcal{A}$ with $0 < |\alpha| < d$ and every axiom $A$ of $P_0$;
- $(\mathrm{R}_1)$: $(\rhd \to ((y \vee \overrightarrow{a z}) \vee u)) \to (\rhd \to ((\overleftarrow{y a} \vee z) \vee u))$, for every letter $a \in \mathcal{A}$;
- $(\mathrm{R}_2)$: $(\rhd \to (\overleftarrow{y a} \vee z)) \to (\rhd \to (y \vee \overrightarrow{a z}))$, for every letter $a \in \mathcal{A}$.

## Remarks

The source defines: "Fix a variable $x^0$ not occurring in $P_0$. Then the code of the letter $a_i \in \mathcal{A}$, for $1 \leq i \leq m$, is a formula $\overline{a_i} := ((x^0 \to \underbrace{x^0) \to \cdots \to x^0}_{i}) \to (x^0 \to (x^0 \to x^0))$." and "Let $x \vee y$ be an abbreviation for the following formula: $(x \to y) \to y$. For a word $\alpha = a_{i_1} \dots a_{i_k} \in \mathcal{A}^+$, we write $\overrightarrow{\alpha}$ as a shortcut for the formula $\overline{a_{i_1}} \vee (\overline{a_{i_2}} \vee \cdots \vee (\overline{a_{i_{k-1}}} \vee \overline{a_{i_k}}))$, and $\overleftarrow{\alpha}$ as a shortcut for the formula $((\overline{a_{i_1}} \vee \overline{a_{i_2}}) \vee \cdots \vee \overline{a_{i_{k-1}}}) \vee \overline{a_{i_k}}$. The notation can be extended to the alphabet $\mathcal{A} \cup \mathcal{V}$, where $\mathcal{V}$ is the infinite set of propositional variables defined above." (p. 5); "Denote by $\rhd$ the following formula $((x^0 \to x^0) \to x^0) \to x^0$." (p. 7); and "Let $T = \langle \mathcal{A}, \mathcal{W}, d \rangle$ be a tag system, $\omega$ a nonempty word over $\mathcal{A}$, and $P_0$ a $\Sigma$-calculus. Recall that $\mathcal{A} = \{a_1, \dots, a_m\}$, $\mathcal{W} = \{\omega_1, \dots, \omega_m\}$, and all $\omega_i$ are assumed to be nonempty. Denote by $P_{T,\omega,P_0}$ a $\Sigma$-calculus with axioms:" (p. 7), followed there by the axioms $(\mathrm{W}_\omega)$, $(\mathrm{T}_1)$, $(\mathrm{T}_2)$, $(\mathrm{H})$, $(\mathrm{R}_1)$ and $(\mathrm{R}_2)$, written "assuming the customary priority of connectives" (p. 2). The source names the variables $y$, $z$ and $u$ of these axioms without saying that they differ from one another and from $x^0$; the page adds it.

## Depends on

- [Propositional calculi with modus ponens and substitution](../propositional-calculi-with-modus-ponens-and.md)
- [Tag systems and cyclic tag systems](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Halting of a tag system](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/halting-of-a-tag-system.md)

## Sources

- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there "Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi", whose page and section numbers are used here: Section 2, p. 2 (the priority of connectives), Section 3.2, p. 5 (the codes of letters and words), and Sections 3.2 and 3.3, p. 7 (the formula $\rhd$ and the axioms of $P_{T,\omega,P_0}$).
