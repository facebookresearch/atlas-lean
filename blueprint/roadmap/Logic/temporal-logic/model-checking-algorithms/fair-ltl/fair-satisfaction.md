# Fair initial paths and fair LTL satisfaction

Fix a transition system $T$ with states $S$, initial states $I\subseteq S$, a transition relation and a labelling $L:S\to 2^{AP}$, without terminal states. A path is an [infinite run](../../../../ComputerScience/concurrency-and-distributed-systems/behavioral-equivalence-and-transition-systems/labelled-transition-systems/omega-run.md) $s_0s_1s_2\dots$ of $T$, initial when $s_0\in I$. An LTL formula holds on a path when it holds on it [as a run](../../linear-temporal-logic/satisfies-2.md) under the valuation that makes an atom $p$ true at a state $s$ exactly when $p\in L(s)$. For propositional formulas $B,C$ over $AP$, the following are unconditional, strong, and weak LTL fairness constraints, respectively:

$$
\mathbf G\mathbf F C,\qquad
\mathbf G\mathbf F B\Rightarrow\mathbf G\mathbf F C,\qquad
\mathbf F\mathbf G B\Rightarrow\mathbf G\mathbf F C.
$$

A fairness assumption $A$ is a finite conjunction of such constraints. A path is fair if $A$ holds on it, read from its first state. The system satisfies $\varphi$ under $A$, written $T\models_A\varphi$, if every fair initial path satisfies $\varphi$. This is a restriction on the **system's paths**, not the acceptance condition on a tableau for $\varphi$.

## Depends on

- [Infinite run](../../../../ComputerScience/concurrency-and-distributed-systems/behavioral-equivalence-and-transition-systems/labelled-transition-systems/omega-run.md)
- [Satisfaction of LTL formulas on runs](../../linear-temporal-logic/satisfies-2.md)
- [Implication in LTL](../../linear-temporal-logic/imp.md)
- [The eventually operator](../../linear-temporal-logic/eventually.md)
- [The always operator](../../linear-temporal-logic/always.md)

## Proof depends on

Definition only.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Definitions 5.25–5.26 (LTL fairness constraints, assumptions and satisfaction).
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slides 12, 14 and 15 (fairness constraints over propositional formulas, assumptions as their conjunctions, fair paths and fair satisfaction).
