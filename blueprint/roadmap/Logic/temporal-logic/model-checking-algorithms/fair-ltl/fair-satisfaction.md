# Fair initial paths and fair LTL satisfaction

Fix a state-labelled transition system without terminal states. For propositional state tests $B,C$, the following are unconditional, strong, and weak LTL fairness constraints, respectively:

$$
\mathbf G\mathbf F C,\qquad
\mathbf G\mathbf F B\Rightarrow\mathbf G\mathbf F C,\qquad
\mathbf F\mathbf G B\Rightarrow\mathbf G\mathbf F C.
$$

A fairness assumption $A$ is a finite conjunction of such constraints. An infinite path is fair if its label word satisfies $A$. The system satisfies $\varphi$ under $A$ if every fair path from every initial state satisfies $\varphi$. This is a restriction on the **system's paths**, not the acceptance condition on a tableau for $\varphi$.

## Depends on

- [Satisfaction of LTL formulas on runs](../../linear-temporal-logic/satisfies-2.md)
- [Implication in LTL](../../linear-temporal-logic/imp.md)
- [The eventually operator](../../linear-temporal-logic/eventually.md)
- [The always operator](../../linear-temporal-logic/always.md)

## Proof depends on

Definition only.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Definitions 5.25–5.26 (LTL fairness constraints, assumptions and satisfaction).
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slides 12, 14 and 15 (fairness constraints, assumptions and fair satisfaction).
