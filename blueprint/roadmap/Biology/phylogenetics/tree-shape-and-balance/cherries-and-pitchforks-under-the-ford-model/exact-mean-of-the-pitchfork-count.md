# Exact mean of the pitchfork count

This page is about the expected number of pitchforks in a random tree grown under Ford's alpha model. It asks for a formula for this mean as a function of the number of leaves $n$ and the parameter $\alpha$, with the size of its remainder term.

**Setting.** Under Ford's alpha model with parameter $\alpha \in [0,1]$ (each new leaf attaches to a pendant edge with weight $1-\alpha$ and to any other edge with weight $\alpha$, total weight $n-\alpha$ for a tree with $n$ leaves), let $A_n$ be the number of pitchforks (three-leaf fringe subtrees) of the tree $T_n$ with $n \ge 3$ leaves, and let $\mathbb{E}$ denote expectation. The remainder term is

$$y_n = \mathbb{E}[A_n] - \frac{1-\alpha}{2(3-2\alpha)}\,n - \frac{\alpha}{2(3-2\alpha)}, \qquad n \ge 3.$$

A term is $O\big(n^{-2(1-\alpha)}\big)$ when its absolute value is at most a constant (depending on $\alpha$) times $n^{-2(1-\alpha)}$ for all $n$.

**Theorem.** For $\alpha \in [0,1]$,

$$\mathbb{E}[A_n] = \frac{1-\alpha}{2(3-2\alpha)}\,n + \frac{\alpha}{2(3-2\alpha)} + y_n, \qquad y_n = O\big(n^{-2(1-\alpha)}\big)\ (\alpha<1).$$

## Expansion

Applying the one-step identity of the joint recursion to the test function $\varphi(a,b) = a$ yields a linear first-order recurrence for the mean, solved by products of the form $\prod (i-k+\alpha)/(i-\alpha)$, whose $n^{-2(1-\alpha)}$ decay supplies the error term.

## Sources

- Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for the Ford model", Theoretical Population Biology 149 (2023), 27–38, <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850: Theorem 4.5(ii) (Section 4).
