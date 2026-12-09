# Natural deduction for intuitionistic first-order logic

Fix a first-order signature $L$, with function symbols and relation symbols; $L$-terms are built from variables with the function symbols. Formulas are built from $\bot$ and the atomic formulas $r(t_1, \dots, t_l)$, for an $l$-ary relation symbol $r$ of $L$ and $L$-terms $t_1, \dots, t_l$ (there is no built-in equality), with $\to$, $\wedge$, $\vee$, $\forall x$ and $\exists x$, and are identified up to renaming of bound variables; $\varphi[x := t]$ is the result of substituting the term $t$ for the free occurrences of $x$ in $\varphi$. A *context* $\Gamma$ is a finite set of formulas, and $\Gamma, \varphi$ is $\Gamma \cup \{\varphi\}$. Derivability $\Gamma \vdash \varphi$ in intuitionistic first-order logic (IQC) is the least relation closed under the following rules (there is no reductio rule):

1. (Assumption) $\Gamma, \varphi \vdash \varphi$;
2. ($\wedge$I) from $\Gamma \vdash \varphi$ and $\Gamma \vdash \psi$ infer $\Gamma \vdash \varphi \wedge \psi$;
3. ($\wedge$E) from $\Gamma \vdash \varphi \wedge \psi$ infer $\Gamma \vdash \varphi$ and $\Gamma \vdash \psi$;
4. ($\vee$I) from $\Gamma \vdash \varphi$ or $\Gamma \vdash \psi$ infer $\Gamma \vdash \varphi \vee \psi$;
5. ($\vee$E) from $\Gamma \vdash \varphi \vee \psi$, $\Gamma, \varphi \vdash \chi$ and $\Gamma, \psi \vdash \chi$ infer $\Gamma \vdash \chi$;
6. ($\to$I) from $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \varphi \to \psi$;
7. ($\to$E) from $\Gamma \vdash \varphi \to \psi$ and $\Gamma \vdash \varphi$ infer $\Gamma \vdash \psi$;
8. ($\bot$E) from $\Gamma \vdash \bot$ infer $\Gamma \vdash \varphi$;
9. ($\forall$I) from $\Gamma \vdash \varphi$ infer $\Gamma \vdash \forall x\, \varphi$, if $x$ is not free in $\Gamma$;
10. ($\forall$E) from $\Gamma \vdash \forall x\, \varphi$ infer $\Gamma \vdash \varphi[x := t]$, for every term $t$;
11. ($\exists$I) from $\Gamma \vdash \varphi[x := t]$, for a term $t$, infer $\Gamma \vdash \exists x\, \varphi$;
12. ($\exists$E) from $\Gamma \vdash \exists x\, \varphi$ and $\Gamma, \varphi \vdash \psi$ infer $\Gamma \vdash \psi$, if $x$ is not free in $\Gamma$ or $\psi$.

For an infinite set $\Gamma$, $\Gamma \vdash \varphi$ means $\Gamma_0 \vdash \varphi$ for some finite $\Gamma_0 \subseteq \Gamma$.

## Depends on

No page: the statement is self-contained.

## Sources

- M. H. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, 1998 (published as volume 149 of *Studies in Logic and the Foundations of Mathematics*, Elsevier, 2006), Section 9.1 (syntax of first-order logic) and Section 9.3 (the natural deduction rules for quantifiers and the convention on renaming of bound variables).
