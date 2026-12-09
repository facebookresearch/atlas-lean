# Natural deduction for intuitionistic first-order logic

Fix a first-order signature $L$, with function symbols and relation symbols; $L$-terms are built from variables with the function symbols. Formulas are level-indexed: a formula at level $n$ has $n$ free variables in scope, and its bound variables are nameless, so formulas are identified up to renaming of bound variables. The formulas at level $n$ are:

- $\bot$;
- the relational atoms $r(t_1, \dots, t_l)$, for each $l$-ary relation symbol $r$ of $L$ and $L$-terms $t_1, \dots, t_l$ over the $n$ free variables (there is no built-in equality);
- $\varphi \to \psi$, $\varphi \wedge \psi$ and $\varphi \vee \psi$ for formulas $\varphi, \psi$ at level $n$;
- $\forall \varphi$ and $\exists \varphi$ for a formula $\varphi$ at level $n + 1$, binding its newest variable.

For a formula $\varphi$ at level $n$, its weakening $\varphi{\uparrow}$ is the formula at level $n + 1$ that embeds $\varphi$ without using the fresh variable, and $\Gamma{\uparrow} = \{\varphi{\uparrow} : \varphi \in \Gamma\}$ for a set $\Gamma$ of formulas at level $n$. For a formula $\varphi$ at level $n + 1$ and an $L$-term $t$ at level $n$, the instantiation $\varphi[x := t]$ is the formula at level $n$ obtained by substituting $t$ for the bound variable.

Derivability $\Gamma \vdash_n \varphi$, for an arbitrary set $\Gamma$ of formulas at level $n$ and a formula $\varphi$ at level $n$, is the least level-indexed relation closed under the following 15 rules (there is no reductio rule):

1. (Assumption) if $\varphi \in \Gamma$, then $\Gamma \vdash_n \varphi$;
2. ($\wedge$I) from $\Gamma \vdash_n \varphi$ and $\Gamma \vdash_n \psi$ infer $\Gamma \vdash_n \varphi \wedge \psi$;
3. ($\wedge$E$_1$) from $\Gamma \vdash_n \varphi \wedge \psi$ infer $\Gamma \vdash_n \varphi$;
4. ($\wedge$E$_2$) from $\Gamma \vdash_n \varphi \wedge \psi$ infer $\Gamma \vdash_n \psi$;
5. ($\vee$I$_1$) from $\Gamma \vdash_n \varphi$ infer $\Gamma \vdash_n \varphi \vee \psi$;
6. ($\vee$I$_2$) from $\Gamma \vdash_n \psi$ infer $\Gamma \vdash_n \varphi \vee \psi$;
7. ($\vee$E) from $\Gamma \vdash_n \varphi \vee \psi$, $\Gamma \cup \{\varphi\} \vdash_n \chi$ and $\Gamma \cup \{\psi\} \vdash_n \chi$ infer $\Gamma \vdash_n \chi$;
8. ($\to$I) from $\Gamma \cup \{\varphi\} \vdash_n \psi$ infer $\Gamma \vdash_n \varphi \to \psi$;
9. ($\to$E) from $\Gamma \vdash_n \varphi \to \psi$ and $\Gamma \vdash_n \varphi$ infer $\Gamma \vdash_n \psi$;
10. ($\bot$E) from $\Gamma \vdash_n \bot$ infer $\Gamma \vdash_n \varphi$;
11. ($\forall$I) from $\Gamma{\uparrow} \vdash_{n+1} \varphi$ infer $\Gamma \vdash_n \forall \varphi$;
12. ($\forall$E) from $\Gamma \vdash_n \forall \varphi$ infer $\Gamma \vdash_n \varphi[x := t]$, for every $L$-term $t$ at level $n$;
13. ($\exists$I) from $\Gamma \vdash_n \varphi[x := t]$, for an $L$-term $t$ at level $n$, infer $\Gamma \vdash_n \exists \varphi$;
14. ($\exists$E) from $\Gamma \vdash_n \exists \varphi$ and $\Gamma{\uparrow} \cup \{\varphi\} \vdash_{n+1} \psi{\uparrow}$ infer $\Gamma \vdash_n \psi$;
15. (Scope strengthening) from $\Gamma{\uparrow} \vdash_{n+1} \varphi{\uparrow}$ infer $\Gamma \vdash_n \varphi$.

In ($\forall$I) and ($\exists$E), freshness of the new variable is expressed by weakening: of $\Gamma$ in both rules, and of $\psi$ in ($\exists$E).

## Depends on

No page: the statement is self-contained.

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Section 9.1 (syntax of first-order logic) and Section 9.3 (the natural deduction rules for quantifiers and the convention on renaming of bound variables).
