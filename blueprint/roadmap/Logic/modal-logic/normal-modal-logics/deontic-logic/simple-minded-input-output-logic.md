# Simple-minded output is characterized by the rules SI, AND and WO

Input/output logic treats a code of conditional norms as a black box: a set of conditions goes in, and the obligations it triggers come out.

Unlike classical consequence, inputs need not be outputs and the operation is not reversible. Norms are pairs of formulas, not formulas with a deontic operator, so input/output logic is not a normal modal logic. The simplest such operation, simple-minded output, detaches the heads of all norms whose bodies follow from the input and closes the result under consequence; its derivation rules are strengthening of the input, conjunction of outputs and weakening of outputs. The source characterizes two of its other operations, basic output and basic reusable output, by modal logics (between $\mathrm{K}_0$ and $\mathrm{K45}$, and for basic reusable output also between $\mathrm{K}_0\mathrm{T}$ and $\mathrm{KT45}$), but knows no straightforward modal characterization of simple-minded output.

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
- *Disjunctive input.* For $G=\{(a,x),(b,x)\}$ and $A=\{a\vee b\}$, $\mathrm{out}_1(G,A)=\mathrm{Cn}(\emptyset)$, although $x$ follows from each disjunct.
- *Conflicting norms.* If $G=\{(a,x),(a,\neg x)\}$, then $x$ and $\neg x$ both lie in $G(\mathrm{Cn}(\{a\}))$, so by the definition $\mathrm{out}_1(G,\{a\})$ is all of $L$: unrestricted output explodes on conflicting norms.

**Other operations of the source.** These are distinct from simple-minded output and are not characterized on this page.

- *Basic output* is $\mathrm{out}_2(G,A)=\bigcap\{\mathrm{Cn}(G(V)) : A\subseteq V,\ V \text{ complete}\}$, where a set is complete if it is maximal consistent or all of $L$; it is characterized by SI, AND, WO and the rule OR (from $(a,x)$ and $(b,x)$ infer $(a\vee b,x)$), and in the disjunctive example above it gives $x\in\mathrm{out}_2(G,\{a\vee b\})$.
- *Simple-minded reusable output* $\mathrm{out}_3(G,A)=\bigcap\{\mathrm{Cn}(G(B)) : A\subseteq B=\mathrm{Cn}(B)\supseteq G(B)\}$ and *basic reusable output* $\mathrm{out}_4(G,A)=\bigcap\{\mathrm{Cn}(G(V)) : A\subseteq V\supseteq G(V),\ V \text{ complete}\}$ let outputs be reused as inputs; they are characterized by adding cumulative transitivity CT (from $(a,x)$ and $(a\wedge x,y)$ infer $(a,y)$) to the rules of simple-minded and of basic output, respectively.

## Expansion

Statement prerequisites:

- [Truth-table evaluation](../../../propositional-logic/propositional-natural-deduction/eval-bool.md)
- [Satisfiable sets of propositions](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable.md)

Proof prerequisites:

- [Compactness](../../../propositional-logic/propositional-natural-deduction/bool-satisfiable-iff-forall-finset.md)

## Sources

- D. Makinson and L. van der Torre, "Input/output logics", *Journal of Philosophical Logic* 29(4) (2000), 383–408, doi:[10.1023/A:1004748624537](https://doi.org/10.1023/A:1004748624537); authors' copy on the second author's institutional site: [source text](https://icr.uni.lu/leonvandertorre/papers/jpl00.pdf), §2 (generating sets, out(G,A)), §3.1 (definition of simple-minded output $\mathrm{out}_1(G,A)=\mathrm{Cn}(G(\mathrm{Cn}(A)))$; Examples 1 and 2), §3.2 (derivability from G with the pair (t,t); rules SI, AND, WO; derivability for sets of inputs; Observation 1 and its proof outline, with the universal order SI, AND, WO), §4.1 (basic output $\mathrm{out}_2$, complete sets, the rule OR; Observation 2), §4.3 (Observation 4: basic output characterized by any modal logic $S$ with $\mathrm{K}_0\subseteq S\subseteq\mathrm{K45}$), §5.1 (reusable outputs $\mathrm{out}_3$, $\mathrm{out}_4$ and the rule CT), §5.2 (Observation 6: $\mathrm{out}_3=\mathrm{deriv}_3$), §5.4 (Observations 10 and 11: $\mathrm{out}_4=\mathrm{deriv}_4$), §5.5 (Observations 14 and 15: basic reusable output characterized by modal logics between $\mathrm{K}_0$ and $\mathrm{K45}$ with the additional premises $m(G)$, or between $\mathrm{K}_0\mathrm{T}$ and $\mathrm{KT45}$; closing remark that no straightforward relabeling or modal characterization of simple-minded output, with or without reusability, is known to the authors).
