# Uniform convergence lets iterated limits be interchanged

Let $F_i : X \to \beta$ for $i \in \iota$ and $f : X \to \beta$, with $\beta$ a uniform space (for example $\mathbb{R}$), and let $p$ be a nontrivial filter on $\iota$ and $p'$ a filter on $X$. Suppose that $F_i \to f$ uniformly on $X$ along $p$; that eventually along $p$, $F_i(x) \to L_i$ as $x$ tends along $p'$; and that $L_i \to \ell$ along $p$. Then $f(x) \to \ell$ as $x$ tends along $p'$. This is the Moore–Osgood theorem.

## Proof sketch

Given an entourage of $\ell$, choose $i$ so that $L_i$ is close to $\ell$ and $F_i$ is uniformly close to $f$; then for $x$ late enough along $p'$, $F_i(x)$ is close to $L_i$, and $f(x)$ is close to $\ell$ by the triangle inequality for entourages.

## Sources

- Mathlib, [TendstoUniformly.tendsto_of_eventually_tendsto](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/UniformConvergence.lean#L626 "TendstoUniformly.tendsto_of_eventually_tendsto"), module `Mathlib.Topology.UniformSpace.UniformConvergence`, at the pinned Mathlib commit.
