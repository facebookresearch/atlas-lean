# Assume–guarantee specifications for reactive designs

Let $V$ be a finite set of Boolean variables, partitioned into inputs $I$ controlled by the environment and outputs $O$ controlled by the system. A state assigns a truth value to each variable in $V$.

The reactive design fragment of linear temporal logic (LTL) consists of specifications that can be written as $\varphi_e \to \varphi_s$. For each side $a$ (environment $e$ or system $s$), the required form is

$$
\varphi_a = \theta_a \land
  \bigwedge_{k\in K_a} \mathbf{G} B_{a,k} \land
  \bigwedge_{h\in H_a} \mathbf{G}\mathbf{F} J_{a,h}.
$$

Here $K_a$ and $H_a$ index finite conjunctions. The initial test $\theta_a$ and the recurrence tests $J_{a,h}$ are propositional formulas over $V$. Each step test $B_{a,k}$ is a Boolean combination of current variables in $V$ and next values $\mathbf{X}v$. On the environment side only $v\in I$ may occur under next; on the system side any $v\in V$ may do so. The operators $\mathbf{X}$, $\mathbf{G}$ and $\mathbf{F}$ mean next, always and eventually, respectively. An empty conjunction (empty $K_a$ or $H_a$) is true.

## Depends on

- [Propositional formulas](../../../../Logic/temporal-logic/b-chi-automata-for-a-fragment-of-linear-temporal/prop-formula.md)
- [Propositional formulas as LTL formulas](../../../../Logic/temporal-logic/b-chi-automata-for-a-fragment-of-linear-temporal/to-ltl.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Implication in LTL](../../../../Logic/temporal-logic/linear-temporal-logic/imp.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)

## Proof depends on

None.

## Sources

- N. Piterman, A. Pnueli and Y. Sa'ar, [*Synthesis of Reactive(1) Designs*](https://www.cse.chalmers.se/~piterman/publications/2006/PPS06.pdf), VMCAI 2006, author copy, §2.1, PDF pp. 2–3 (operators and the three parts of each side), and §2.2, PDF p. 3 (states and partition of the variables). [Springer edition](https://doi.org/10.1007/11609773_24), LNCS 3855, pp. 364–380 (not read; unverified).
