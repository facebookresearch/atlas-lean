# What is the exact worst-case length ratio of GREEDY?

What is the least constant $C$ such that $|g|\le C\,\mathrm{OPT}(S)$ for every finite nonempty substring-free set $S$ of nonempty strings over a finite alphabet and every permitted greedy output $g$? Here $\mathrm{OPT}(S)$ is the length of a shortest common superstring; a greedy step merges an ordered pair of distinct current strings of maximum suffix–prefix overlap. No tie-breaking rule is prescribed.

To determine the constant, a bound valid for **every** input and execution must match what **some** inputs and executions can approach: for each $\varepsilon>0$ there must be an $S$ and a permitted $g$ with $|g|/\mathrm{OPT}(S)>C-\varepsilon$. A single input attaining $C$ is not required. This is the question posed in the cited version, not an assertion of a value or of its present status.

## Depends on

- [Worst-case length ratio of GREEDY](worst-case-length-ratio.md)

## Proof depends on

None.

## Sources

- N. Chukhin et al., [*The Greedy Superstring Conjecture Is False*](https://arxiv.org/abs/2609.01365v2), arXiv:2609.01365v2 (November 6, 2026), §1, in particular the paragraph before “Our Contributions,” Theorem 1.1 and Corollary 1.2; §§2.1–2.2 for the algorithm.
