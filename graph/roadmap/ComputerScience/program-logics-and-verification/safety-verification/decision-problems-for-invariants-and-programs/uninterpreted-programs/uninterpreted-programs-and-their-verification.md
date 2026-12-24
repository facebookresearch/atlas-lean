# Uninterpreted programs and their verification problem

An uninterpreted program is a finite while program (each concrete program and postcondition mentions finitely many variables from an ambient variable type $V$) whose assignments apply uninterpreted function symbols and whose conditions compare variables. It is correct if every execution that is feasible in some data model ends in a state satisfying an equality postcondition.

**Programs.** Fix an arbitrary ambient type $V$ of variables and an algebraic signature $\Sigma = (\mathcal{C}, \mathcal{F})$ of constants and function symbols with arities, containing a constant $\hat{x}$ for the initial value of each $x \in V$. Programs (with relations and constants eliminated, which loses no generality) are

$$
s ::= \mathtt{skip} \mid x := y \mid x := f(\vec{z}) \mid \mathtt{assume}(c) \mid s ; s \mid \mathtt{if}\ c\ \mathtt{then}\ s\ \mathtt{else}\ s \mid \mathtt{while}\ c\ s, \qquad c ::= x = y \mid x \ne y,
$$

with $x, y \in V$, $f \in \mathcal{F}$ and $\vec{z}$ a tuple of variables.

**Executions.** Executions are words over the letters $x := y$, $x := f(\vec{z})$, $\mathtt{assume}(x = y)$, $\mathtt{assume}(x \ne y)$. The complete executions $\mathrm{Exec}(s)$ are defined by $\mathrm{Exec}(\mathtt{skip}) = \varepsilon$, a letter for each assignment and assume, concatenation for $;$, $\mathtt{assume}(c) \cdot \mathrm{Exec}(s_1) \cup \mathtt{assume}(\neg c) \cdot \mathrm{Exec}(s_2)$ for the conditional and $[\mathtt{assume}(c) \cdot \mathrm{Exec}(s)]^* \cdot \mathtt{assume}(\neg c)$ for the loop; partial executions are their prefixes. The term $\mathrm{comp}(\rho, x)$ computed for $x$ by $\rho$ is $\hat{x}$ for the empty execution, is updated by $x := y$ to $\mathrm{comp}(\rho, y)$ and by $x := f(z_1, \dots, z_r)$ to $f(\mathrm{comp}(\rho, z_1), \dots, \mathrm{comp}(\rho, z_r))$; $\mathrm{Terms}(\rho)$ is the set of terms computed along $\rho$. The equality assumes $\alpha(\rho)$ are the pairs $(\mathrm{comp}(\sigma, x), \mathrm{comp}(\sigma, y))$ for each prefix $\sigma \cdot \mathtt{assume}(x = y)$ of $\rho$, and the disequality assumes $\beta(\rho)$ are defined likewise.

**Verification problem.** A data model $\mathcal{M}$ interprets the constants and function symbols over a universe; $\rho$ is feasible in $\mathcal{M}$ if $\mathcal{M}$ equates the two terms of every pair in $\alpha(\rho)$ and distinguishes those of every pair in $\beta(\rho)$. Postconditions are formulas $\varphi ::= x = y \mid \varphi \vee \varphi \mid \neg\varphi$ over $V$. Given $s$ and $\varphi$, the verification problem asks whether for every data model $\mathcal{M}$ with a nonempty universe and every $\rho \in \mathrm{Exec}(s)$ feasible in $\mathcal{M}$, $\mathcal{M}$ satisfies $\varphi$ when each $x$ denotes the value of $\mathrm{comp}(\rho, x)$. The program $s$ is correct for $\varphi$ if and only if the program $s ; \mathtt{if}\ \neg\varphi\ \mathtt{then}\ \mathtt{skip}\ \mathtt{else}\ \mathtt{assume}(x \ne x)$, with $x$ a variable of $\varphi$, has no complete execution feasible in any data model with a nonempty universe.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, "Decidable verification of uninterpreted programs", *Proceedings of the ACM on Programming Languages* 3(POPL), 29 pages, 2019, <https://doi.org/10.1145/3290359>; read as arXiv:1811.00192v4, <https://arxiv.org/abs/1811.00192v4>: Section 2 (signatures, program syntax, executions, computed terms, assumes, feasibility and the definition of the verification problem) of that version.

The source fixes a finite ambient set $V$ of variables (§§2.2–2.3, Definitions 1 and 4); the extension of this reduction to an arbitrary ambient variable type $V$ (where each concrete program and postcondition still uses finitely many variables, and a variable of $\varphi$ supplies the impossible branch) is derived here.
