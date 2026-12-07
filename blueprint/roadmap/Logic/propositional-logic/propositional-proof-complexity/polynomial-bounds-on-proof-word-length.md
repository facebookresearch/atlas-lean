# Polynomial bounds on proof length in symbols

For a [proof system](proof-systems-for-a-language.md) $P:\Gamma^*\to\Delta^*$ for $L$, polynomial boundedness means that some natural-coefficient polynomial $p$ satisfies: for every $y\in L$ there is an $x\in\Gamma^*$ with $P(x)=y$ and $|x|\le p(|y|)$. Both lengths count alphabet symbols. The bound is uniform in $y$; it is not a requirement to find such an $x$ in polynomial time.

## Sources

- [`Cslib.Complexity.CookReckhowSystem.PolynomiallyBounded`](https://github.com/facebookresearch/atlas-lean/blob/f93c474d27bdd7e69a0ac8634d4f209b85928d84/CSLibExt/Logics/Propositional/CookReckhowProperties.lean#L81-L82).
- S. A. Cook and R. A. Reckhow, [“The Relative Efficiency of Propositional Proof Systems”](https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf), *Journal of Symbolic Logic* 44 (1979), 36–50, §1, Definition 1.3, p. 37 (a single polynomial bounding proof length).
