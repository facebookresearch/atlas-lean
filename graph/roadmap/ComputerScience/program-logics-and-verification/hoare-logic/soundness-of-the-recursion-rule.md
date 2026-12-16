# Soundness of the recursion rule

Commands are atomic nondeterministic actions $\mathbf{do}\ f$ (with $f$ mapping each state to a set of successor states), sequencing,
conditionals, loops and $\mathbf{call}$ of a single parameterless procedure with body $\mathit{body}$. The big-step relation $s \xrightarrow{c} t$ is
defined inductively, with $s \xrightarrow{\mathbf{call}} t$ whenever $s \xrightarrow{\mathit{body}} t$. The depth-indexed relation $s \xrightarrow{c}_n t$ is
defined by the same rules except that $s \xrightarrow{\mathbf{call}}_{n+1} t$ whenever $s \xrightarrow{\mathit{body}}_n t$.

Assertions $P(z, s)$ depend on an auxiliary state $z$ and the program state $s$. A triple $\{P\}\,c\,\{Q\}$ is *valid* if
$s \xrightarrow{c} t$ and $P(z, s)$ imply $Q(z, t)$ for all $z$, and *valid at depth* $n$ if the same holds for $\xrightarrow{c}_n$. Judgements
$C \vdash \{P\}\,c\,\{Q\}$ carry a context $C$ of assumed triples, and $C \models \{P\}\,c\,\{Q\}$ means that validity of every triple of $C$
implies validity of $\{P\}\,c\,\{Q\}$ (similarly at depth $n$). Writing $P \wedge b$ for $\lambda z\,s.\ P(z, s) \wedge b(s)$, the rules are, in every context $C$: $C \vdash \{\lambda z\,s.\ \forall t \in f(s).\ Q(z, t)\}\ \mathbf{do}\ f\ \{Q\}$; from $C \vdash \{P\}\,c_1\,\{R\}$ and $C \vdash \{R\}\,c_2\,\{Q\}$ infer $C \vdash \{P\}\,c_1; c_2\,\{Q\}$; from $C \vdash \{P \wedge b\}\,c_1\,\{Q\}$ and $C \vdash \{P \wedge \neg b\}\,c_2\,\{Q\}$ infer $C \vdash \{P\}\,\mathbf{if}\ b\ \mathbf{then}\ c_1\ \mathbf{else}\ c_2\,\{Q\}$; from $C \vdash \{P \wedge b\}\,c\,\{P\}$ infer $C \vdash \{P\}\,\mathbf{while}\ b\ \mathbf{do}\ c\,\{P \wedge \neg b\}$; and the consequence rule: from $C \vdash \{P'\}\,c\,\{Q'\}$ infer $C \vdash \{P\}\,c\,\{Q\}$ whenever, for all states $s$ and $t$, $\forall z.\ (P'(z, s) \Rightarrow Q'(z, t))$ implies $\forall z.\ (P(z, s) \Rightarrow Q(z, t))$. Besides these, the system has the recursion rule and the assumption rule:

$$\frac{\{(P, \mathbf{call}, Q)\} \vdash \{P\}\,\mathit{body}\,\{Q\}}{\emptyset \vdash \{P\}\,\mathbf{call}\,\{Q\}} \qquad \{(P, \mathbf{call}, Q)\} \vdash \{P\}\,\mathbf{call}\,\{Q\}.$$

**Theorem.** If $C \vdash \{P\}\,c\,\{Q\}$ then $C \models_n \{P\}\,c\,\{Q\}$ for every $n$, and $C \models \{P\}\,c\,\{Q\}$.

## Sources

- T. Nipkow, "Hoare logics for recursive procedures and unbounded nondeterminism", *Computer Science Logic (CSL 2002)*, LNCS 2471, Springer, 2002, <https://www21.in.tum.de/~nipkow/pubs/csl02.pdf>: Section 2 (both semantics, monotonicity and lemma exec-iff-execn) and Section 3 (validity, the proof system and the soundness theorem). All proofs are checked in Isabelle/HOL.
- K. R. Apt, F. S. de Boer and E.-R. Olderog, *Verification of Sequential and Concurrent Programs*, 3rd ed., Springer, 2009.
