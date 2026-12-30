# Executions of while programs over a first-order structure

A while program over a first-order language can be run in any structure for that language: its terms compute the assigned values, and its guards are tested as formulas. The execution relation $\langle C,s\rangle\Downarrow t$ says that the program $C$, started in the store $s$, terminates in the store $t$.

**Setting.** Let $L$ be a first-order language, $M$ an $L$-structure and $\mathrm{Var}$ a set of program variables. Programs are the [unannotated while commands](../verification-condition-generation/cmd.md) over $L$ and $\mathrm{Var}$, built from assignments $x:=e$ with $e$ an $L$-term, sequences $C_1;C_2$, conditionals and while loops whose guards are $L$-formulas, all with variables in $\mathrm{Var}$. A *store* is a function $s:\mathrm{Var}\to M$. Write $e(s)$ for the value of the term $e$ in $M$, and $s\models\varphi$ for the truth of the formula $\varphi$ in $M$, when each free variable $x$ has the value $s(x)$. The store $s[x\mapsto m]$ agrees with $s$ except that its value at $x$ is $m$.

**Definition.** The **execution relation** $\langle C,s\rangle\Downarrow t$, between programs $C$ and stores $s$, $t$, is the least relation such that:

1. $\langle x:=e,\,s\rangle\Downarrow s[x\mapsto e(s)]$;
2. $\langle C_1;C_2,\,s\rangle\Downarrow t$ if $\langle C_1,s\rangle\Downarrow u$ and $\langle C_2,u\rangle\Downarrow t$ for some store $u$;
3. $\langle \mathbf{if}\ \varphi\ \mathbf{then}\ C_1\ \mathbf{else}\ C_2,\,s\rangle\Downarrow t$ if $s\models\varphi$ and $\langle C_1,s\rangle\Downarrow t$, or if $s\not\models\varphi$ and $\langle C_2,s\rangle\Downarrow t$;
4. $\langle \mathbf{while}\ \varphi\ \mathbf{do}\ C,\,s\rangle\Downarrow s$ if $s\not\models\varphi$;
5. $\langle \mathbf{while}\ \varphi\ \mathbf{do}\ C,\,s\rangle\Downarrow t$ if $s\models\varphi$, $\langle C,s\rangle\Downarrow u$ and $\langle \mathbf{while}\ \varphi\ \mathbf{do}\ C,\,u\rangle\Downarrow t$ for some store $u$.

A program has no execution from $s$ when it does not terminate from $s$. A variable **occurs** in $C$ if it is the target of an assignment in $C$, occurs in the term of an assignment in $C$, or occurs free in a guard of $C$. A program is **quantifier-free** if all its guards are quantifier-free formulas.

## Depends on

- [Unannotated while commands](../verification-condition-generation/cmd.md)

## Sources

- S. A. Cook, "Soundness and completeness of an axiom system for program verification", *SIAM Journal on Computing* 7(1):70–90, 1978, <http://www.cs.utoronto.ca/~sacook/homepage/soundness.pdf>: Section 2 (numerical expressions are terms, Boolean expressions are quantifier-free formulas), Section 3 (states, and the clauses of the computation function for assignments, compound, conditional and while statements, with the last state of a finite computation as its output) and Section 4 (the free set of a statement). Cook's language also has blocks and procedures; this page keeps the while-program fragment and states its terminating computations as a relation between stores.
