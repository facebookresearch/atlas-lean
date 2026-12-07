# Joint pmf recursion for cherries and pitchforks

This page is about the exact joint distribution of the numbers of cherries and pitchforks in a random tree grown under Ford's alpha model. It asks how the joint probability mass function for a tree with $n+1$ leaves can be computed from the one for a tree with $n$ leaves.

**Setting.** Under Ford's alpha model with parameter $\alpha \in [0,1]$ (each new leaf attaches to a pendant edge with weight $1-\alpha$ and to any other edge with weight $\alpha$, total weight $n-\alpha$ for a tree with $n$ leaves), let $C_n$ and $A_n$ be the numbers of cherries (two-leaf fringe subtrees) and pitchforks (three-leaf fringe subtrees) of the tree $T_n$ with $n$ leaves. Here $a$ and $b$ are integers, and $\mathbb{P}(A_n=a, C_n=b)$ is the probability that $T_n$ has exactly $a$ pitchforks and exactly $b$ cherries.

**Theorem (joint recursion).** For $n \ge 3$, $0 \le a \le n/3$ and $1 \le b \le n/2$,

$$\begin{aligned} \mathbb{P}(A_{n+1}=a, C_{n+1}=b) ={}& \frac{2a + \alpha(n-a-b-1)}{n-\alpha}\,\mathbb{P}(A_n=a, C_n=b) + \frac{(1-\alpha)(a+1)}{n-\alpha}\,\mathbb{P}(A_n=a+1, C_n=b-1) \\ &+ \frac{(2-\alpha)(b-a+1)}{n-\alpha}\,\mathbb{P}(A_n=a-1, C_n=b) + \frac{(1-\alpha)(n-a-2b+2)}{n-\alpha}\,\mathbb{P}(A_n=a, C_n=b-1). \end{aligned}$$

## Expansion

Condition on $(A_n,C_n) = (a,b)$ and classify the $n$ leaves' pendant edges and the $n-1$ internal edges by how an insertion there changes the counts: inserting into a pendant edge of a pitchfork's cherry or the pitchfork's single leaf destroys or keeps structures in fixed ways, inserting into a pendant edge of a lone leaf creates a cherry, and so on. Summing the weights $1-\alpha$ or $\alpha$ of the edges of each class, divided by $n-\alpha$, gives the four transition probabilities.

## Sources

- Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for the Ford model", Theoretical Population Biology 149 (2023), 27–38, <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850: Theorem 4.1 (Section 4).
