# Abstract argumentation frameworks and admissible sets

An abstract argumentation framework forgets what arguments say and keeps only who attacks whom. A rational agent should accept a set of arguments that does not attack itself and that can defend each of its members against every attacker; such sets are called admissible, and the maximal ones are the credulous (preferred) positions in the debate.

**Definition.** An *argumentation framework* is a pair $\mathrm{AF}=(\mathrm{AR},\mathit{attacks})$ of a set $\mathrm{AR}$ of arguments and a binary relation $\mathit{attacks}\subseteq\mathrm{AR}\times\mathrm{AR}$; $A$ attacks $B$ when $(A,B)\in\mathit{attacks}$, and a set $S$ attacks $B$ when some member of $S$ does. For $S\subseteq\mathrm{AR}$:

- $S$ is *conflict-free* if no $A,B\in S$ satisfy $A$ attacks $B$;
- an argument $A$ is *acceptable with respect to* $S$ if every argument attacking $A$ is attacked by $S$;
- $S$ is *admissible* if it is conflict-free and every member of $S$ is acceptable with respect to $S$;
- a *preferred extension* is an admissible set that is maximal with respect to set inclusion;
- a conflict-free set $S$ is a *stable extension* if it attacks every argument that does not belong to $S$.

The empty set is always admissible.

**Examples.**

- *Nixon diamond:* $\mathrm{AR}=\{A,B\}$ with $A$ and $B$ attacking each other ("Nixon is anti-pacifist since he is a republican" against "Nixon is a pacifist since he is a quaker"). The preferred extensions are $\{A\}$ and $\{B\}$.
- *An exchange with a rebuttal:* $\mathrm{AR}=\{i_1,i_2,a\}$ with $i_1$ and $a$ attacking each other and $i_2$ attacking $a$. The only preferred extension is $\{i_1,i_2\}$.
- *Self-attack:* if $\mathrm{AR}=\{A\}$ and $A$ attacks $A$, the only admissible set, and so the only preferred extension, is $\emptyset$.

**Limits.** Arguments have no internal structure in this framework; frameworks may be infinite, and nothing requires them to be *finitary*, that is, to give each argument only finitely many attackers.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. M. Dung, "On the acceptability of arguments and its fundamental role in nonmonotonic reasoning, logic programming and n-person games", *Artificial Intelligence* 77(2) (1995), 321–357, doi:[10.1016/0004-3702(94)00041-X](https://doi.org/10.1016/0004-3702(94)00041-X), §2, Definition 2 (argumentation framework), Remark 4 (a set attacks an argument), Definition 5 (conflict-free), Definition 6 (acceptable, admissible), Definition 7 (preferred extension), Definition 13 (stable extension), Examples 3, 8 and 9, the self-attacking framework in the proof of Lemma 15, and Definition 27 (finitary frameworks, p. 330).
