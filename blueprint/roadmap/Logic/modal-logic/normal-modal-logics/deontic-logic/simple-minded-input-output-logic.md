# Simple-minded output is characterized by the rules SI, AND and WO

Input/output logic treats a code of conditional norms as a black box: a set of conditions goes in, and the obligations it triggers come out.

Unlike classical consequence, inputs need not be outputs and the operation is not reversible. Norms are pairs of formulas, not formulas with a deontic operator, so input/output logic is not a normal modal logic, although the source also characterizes its operations by means of modal operators. The simplest such operation, simple-minded output, detaches the heads of all norms whose bodies follow from the input and closes the result under consequence; its derivation rules are strengthening of the input, conjunction of outputs and weakening of outputs.

**Definitions.** Let $L$ be a classical propositional language, and for $X\subseteq L$ let $\mathrm{Cn}(X)$ be the set of formulas made true by every valuation that makes all members of $X$ true (with $\bot$ false); write $b\vdash a$ for $a\in\mathrm{Cn}(\{b\})$. A *generating set* is a set $G\subseteq L\times L$ of pairs $(a,x)$, read as conditional norms with body $a$ and head $x$. For $X\subseteq L$ put $G(X)=\{x : (a,x)\in G \text{ for some } a\in X\}$. The *simple-minded output* of an input $A\subseteq L$ is

$$
\mathrm{out}_1(G,A)=\mathrm{Cn}\bigl(G(\mathrm{Cn}(A))\bigr).
$$

A pair $(a,x)$ is *derivable* from $G$, written $(a,x)\in\mathrm{deriv}_1(G)$ or $x\in\mathrm{deriv}_1(G,a)$, if it lies in the least set of pairs that contains $G$ and the pair $(t,t)$ for a tautology $t$ and is closed under

- SI: from $(a,x)$ infer $(b,x)$ whenever $b\vdash a$;
- AND: from $(a,x)$ and $(a,y)$ infer $(a,x\wedge y)$;
- WO: from $(a,x)$ infer $(a,y)$ whenever $x\vdash y$.

For a set $A$, $x\in\mathrm{deriv}_1(G,A)$ means $x\in\mathrm{deriv}_1(G,a)$ for some conjunction $a$ of finitely many elements of $A$, the empty conjunction being a tautology.

**Theorem.** For every generating set $G$ and input $A$: $\mathrm{out}_1(G,A)=\mathrm{deriv}_1(G,A)$.

The source's proof shows more: every derivation can be put in the order SI, then AND, then WO.

**Examples.**

- *No identity, no contraposition.* For distinct letters $a,x$ and $G=\{(a,x)\}$: $\mathrm{out}_1(G,\{a\})=\mathrm{Cn}(x)$, which does not contain $a$; and $x\in\mathrm{out}_1(G,\{a\})$ while $\neg a\notin\mathrm{out}_1(G,\{\neg x\})=\mathrm{Cn}(\emptyset)$.
- *Disjunctive input.* For $G=\{(a,x),(b,x)\}$ and $A=\{a\vee b\}$, $\mathrm{out}_1(G,A)=\mathrm{Cn}(\emptyset)$, although $x$ follows from each disjunct. Basic output, which adds a rule for disjunction of inputs, is designed for such cases.
- *Conflicting norms.* If $G=\{(a,x),(a,\neg x)\}$, then $x$ and $\neg x$ both lie in $G(\mathrm{Cn}(\{a\}))$, so by the definition $\mathrm{out}_1(G,\{a\})$ is all of $L$: unrestricted output explodes on conflicting norms.

## Depends on

- [Truth-table evaluation](../../../propositional-logic/propositional-natural-deduction/eval-bool.md)
- [Satisfiable sets of propositions](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable.md)

## Proof depends on

- [Compactness](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable-iff-forall-finset.md)
- [Completeness for truth tables](../../../propositional-logic/propositional-natural-deduction/derivable-in-cpl-iff.md)

## Sources

- D. Makinson and L. van der Torre, "Input/output logics", *Journal of Philosophical Logic* 29(4) (2000), 383–408, doi:[10.1023/A:1004748624537](https://doi.org/10.1023/A:1004748624537); authors' copy on the second author's institutional site: [source text](https://icr.uni.lu/leonvandertorre/papers/jpl00.pdf), §2 (generating sets, out(G,A)), §3.1 (definition of simple-minded output $\mathrm{out}_1(G,A)=\mathrm{Cn}(G(\mathrm{Cn}(A)))$; Examples 1 and 2), §3.2 (derivability from G with the pair (t,t); rules SI, AND, WO; derivability for sets of inputs; Observation 1 and its proof outline, with the universal order SI, AND, WO), §4.1 (basic output and the rule for disjunctive inputs), §4.3 and §5.5 (modal formulations of basic and reusable output).
