# Independent repetition of an algorithm that errs only on no-instances

Let $A$ be a Monte Carlo algorithm for a decision problem, and let $p > 0$ be a real number. Suppose that on
every yes-instance $A$ outputs yes, and that on every no-instance $A$ outputs no with probability at least
$p$. For an integer $t \ge 1$, let $A_t$ be the algorithm that, on an input $x$, runs $A$ on $x$ independently
$t$ times and outputs no if at least one run outputs no, and yes otherwise. The page assumes that $p \le 1$,
and that the runs are independent: writing $1$ for yes and $0$ for no, the outputs $X_1, \dots, X_t$ of the
$t$ runs are independent random variables, each distributed as the output of $A$ on $x$. Then $A_t$ outputs
yes on every yes-instance, and on every input $x$ the probability that $A_t$ outputs a wrong answer is at
most

$$
(1 - p)^t \le e^{-pt}.
$$

## Remarks

The page adds the assumption that $p \le 1$ and the assumption that the $t$ runs are independent.

## Depends on

- [Las Vegas and Monte Carlo algorithms](../las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [All Miss le exp](../all-miss-le-exp.md)

## Sources

- G. Valiant, updated by M. Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1, "Computational Models, and the Schwartz-Zippel Randomized Polynomial Identity Test", Stanford University, notes dated January 3, 2022, <https://web.stanford.edu/class/archive/cs/cs265/cs265.1224/Lectures/Lecture1/l1.pdf>, Section 2, p. 3: a 1-sided error Monte Carlo algorithm outputs yes on yes-instances and no with probability at least $p > 0$ on no-instances; running it $t$ times and answering no if some run answers no, and yes otherwise, errs with probability at most $(1 - p)^t$, which is at most $e^{-pt}$ since $1 - x \le e^{-x}$. Definition 2.1 (p. 1) gives the model: a machine with access to independent fair coin flips.
