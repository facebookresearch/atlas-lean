# Computable empirical risk minimization

Let $\mathcal H$ be a class of total computable functions $\mathbb N\to\{0,1\}$. A **computable implementation of empirical risk minimization** (ERM) for $\mathcal H$ is a single algorithm that, on every finite sequence $S=((x_k,y_k))_{k=1}^n$ of inputs $x_k\in\mathbb N$ and labels $y_k\in\{0,1\}$, halts and returns a program for some $h\in\mathcal H$ minimizing

$$
\bigl|\{k:1\le k\le n,\ h(x_k)\ne y_k\}\bigr|
$$

among all members of $\mathcal H$. Repetitions count separately. Ties may be broken arbitrarily, including on the empty sequence, where every member makes zero mistakes.

## Depends on

- [The 0-1 loss as an abstract loss](../../risk-of-the-0-1-loss/zero-one-loss.md)
- [ERM learner](../../empirical-risk-minimization/is-ermlearner.md)

## Proof depends on

None.

## Sources

- Tom F. Sterkenburg, [*On characterizations of learnability with computable learners*](https://proceedings.mlr.press/v178/sterkenburg22a/sterkenburg22a.pdf), COLT 2022, PMLR 178, §2.1, Definition 2; §2.2, Fact 1; §2.3, representation by programs; §3.1, proof of Theorem 8 (mistake counts).
