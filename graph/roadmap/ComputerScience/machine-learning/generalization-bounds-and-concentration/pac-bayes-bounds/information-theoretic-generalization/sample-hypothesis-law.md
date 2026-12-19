# Joint law of a sample and a learned hypothesis

Let $\mathcal Z$ and $\mathcal W$ be measurable spaces and let $n \ge 0$ be an integer. A randomized learning algorithm is a Markov kernel $\kappa$ from $\mathcal Z^n$ to $\mathcal W$: given a sample $s$, it draws a hypothesis from the probability measure $\kappa(s,\cdot)$.

For a probability measure $\mu$ on $\mathcal Z$, draw an i.i.d. sample $S \sim \mu^{\otimes n}$ and then $W$ according to $\kappa(S,\cdot)$. The **joint law** of $(S,W)$ is the composition-product

$$
P_{S,W} = \mu^{\otimes n} \otimes \kappa.
$$

The definition also takes an arbitrary measure $\mu$ and an arbitrary kernel $\kappa$, without requiring the result to be a probability measure. For a measurable set $A \subseteq \mathcal Z^n \times \mathcal W$ it gives

$$
P_{S,W}(A) = \int^{-} \kappa(s,\{w : (s,w)\in A\})\,d\mu^{\otimes n}(s)
$$

when $\mu^{\otimes n}$ and $\kappa$ are both s-finite, and the zero measure otherwise. Here $\int^{-}$ is the integral of a function with values in $[0,\infty]$, so $P_{S,W}(A)$ may be infinite. S-finite means a countable sum of finite measures or of finite kernels, respectively, with each finite kernel having uniformly bounded total mass. For $n=0$ the only sample is the empty tuple.

## Sources

- A. Xu and M. Raginsky, [*Information-theoretic analysis of generalization capability of learning algorithms*](https://proceedings.neurips.cc/paper/2017/file/ad71c82b22f4f65b9398f76d8be4c615-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §1, p. 2, equations (1) and (4): the sampling experiment and joint probability law.
- The extension to general measures and kernels uses [the composition-product convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L40-L62) of Mathlib.
