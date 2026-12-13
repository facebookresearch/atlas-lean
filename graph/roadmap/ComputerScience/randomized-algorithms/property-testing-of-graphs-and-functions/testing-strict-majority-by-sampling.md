# Testing strict majority by sampling

Let $L$ be the set of binary strings in which ones form a strict majority. There is a universal real constant $C > 0$ such that, for every real $0 < \varepsilon \le 1$, there are a positive integer sample count $m \le C/\varepsilon^2$ and an integer cutoff $0 \le t \le m$, chosen for fixed $\varepsilon$ independently of the input length, such that for every integer $0 \le k \le m$, $t < k$ if and only if $k/m > 1/2 - \varepsilon/2$. There is also a real constant $K > 0$, chosen before the input length, with the following guarantees for every binary string $x$ of nonzero length $n = |x| \ge 4/\varepsilon$.

The tester samples $m$ positions independently and uniformly with replacement, using a seed uniform over all maps from the $m$ sample indices to the $n$ input positions, reads precisely those positions, and accepts if and only if the sampled number of ones exceeds $t$, equivalently if the observed fraction of ones exceeds $1/2 - \varepsilon/2$. It accepts members of $L$ with probability at least $2/3$, and accepts strings $\varepsilon$-far from $L$ with probability at most $1/3$, where $\varepsilon$-far means that the Hamming distance from $x$ to every string in $L$ of length $n$ is greater than $\varepsilon n$.

The direct-access cost model uses an ideal uniform-address sampling primitive, with $m,t$ precomputed for fixed $\varepsilon$. A replay starts with zero ones and zero steps, charges five steps per sample (a uniform draw, a direct bit read, a branch, a counter addition and loop control), and charges one final integer comparison. For every such input and every seed, the replay's answer agrees with the tester's answer and its step count is exactly $5m + 1$. Each step costs $\log_2 n + \log_2(m+1) + 4$ bit operations, where $\log_2$ denotes the integer floor logarithm. The total cost is at most $K(\log_2 n + 1)$ for every such input and seed.

## Expansion

Statement prerequisites:

- [Local test on a proof string](../../../TheoryOfComputation/pcp-and-inapproximability/pcp-verifiers-and-local-tests/local-test-on-a-proof-string.md)

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008, Exercise 10.9.
- O. Goldreich, "Introduction to Property Testing", Cambridge University Press, 2017.
