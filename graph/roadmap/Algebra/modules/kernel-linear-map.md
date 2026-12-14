# Kernel of a linear map as a submodule of its source

Let $R$ and $R_2$ be semirings, $M$ a [module](module.md) over $R$ and $M_2$ a module over $R_2$. Let $\tau \colon R \to R_2$ be a ring homomorphism and let $f \colon M \to M_2$ be $\tau$-semilinear: $f(x + y) = f(x) + f(y)$ and $f(rx) = \tau(r) f(x)$ for all $x, y \in M$ and $r \in R$. The *kernel* of $f$ is the $R$-[submodule](submodule.md) of $M$ whose elements are exactly the $x \in M$ with $f(x) = 0$.

## Sources

- The Stacks Project, *Algebra*, [Tag 05CW](https://stacks.math.columbia.edu/tag/05CW), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 10.90, Lemma 10.90.3, for the kernels $\Ker(\varphi)$ of module homomorphisms.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the kernel as a submodule of the source: `LinearMap.ker`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Ker.lean#L50-L59.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for membership in the kernel: `LinearMap.mem_ker`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/Ker.lean#L60-L64.
