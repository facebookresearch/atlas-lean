# One ordinary completion step preserves orientation

Fix a ranked signature, its finite terms with variables, and a reduction ordering $\succ$. Write $u\to_R v$ for a rewrite at any position by a substitution instance of a rule in $R$. If $(E,R)\vdash(E',R')$ is one ordinary Knuth–Bendix completion transition, then

$$\bigl(\forall u,v,\ u\to_R v\ \Longrightarrow\ u\succ v\bigr)\quad\Longrightarrow\quad\bigl(\forall u,v,\ u\to_{R'}v\ \Longrightarrow\ u\succ v\bigr).$$

This is an implication between two properties of rule sets. It does not say that every pending equation is orientable, that $R'=R$, or that the completion procedure terminates.

## Proof sketch

Test each added rule first at its root. Orient adds $s\to t$ only if $s\succ t$. R-Simplify-Rule replaces $s\to t$ by $s\to v$ after rewriting $t$ to $v$ with a retained rule. The hypothesis gives $s\succ t$ and $t\succ v$; transitivity gives $s\succ v$. L-Simplify-Rule removes a rule and adds an **equation**, not a new rule. Delete, Deduce and Simplify-Eq leave the rule set unchanged. Finally, stability under substitution and compatibility with term contexts lift every surviving or new root comparison to every one-step $R'$-rewrite.

## Depends on

- [The six ordinary completion transitions](knuth-bendix-completion.md)
- [Reduction ordering on terms](../reduction-ordering.md)

## Proof depends on

- [The forward use of oriented rules in the proof: lifting a rule comparison to a contextual rewrite](../reduction-orderings-characterize-termination.md)

## Sources

- U. Waldmann, [*Automated Reasoning*](https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf), winter semester 2019/20, §4.6, the six rules on p. 123 and Lemma 4.34 on p. 124. The sketch supplies the cases; §4.5, Theorem 4.19, p. 115, gives the contextual-rewrite argument.
