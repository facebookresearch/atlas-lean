# Polynomial-time translation between proof systems

Let $P_1:\Gamma_1^*\to\Delta^*$ and $P_2:\Gamma_2^*\to\Delta^*$ be [proof systems for the same language](proof-systems-for-a-language.md) $L$. The system $P_2$ polynomially simulates $P_1$ if a total polynomial-time translator $g:\Gamma_1^*\to\Gamma_2^*$ satisfies $P_2(g(x))=P_1(x)$ for every proof word $x$. Running time is measured in the bit encoding of the input proof word; the translated proof must give the same conclusion word.

## Sources

- [`Cslib.Complexity.CookReckhowSystem.PSimulates`](https://github.com/facebookresearch/atlas-lean/blob/f93c474d27bdd7e69a0ac8634d4f209b85928d84/CSLibExt/Logics/Propositional/CookReckhowProperties.lean#L109-L110).
- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, Definition 1.5, p. 38. Proposition 1.6 separately states what such a translation implies for polynomial boundedness.
