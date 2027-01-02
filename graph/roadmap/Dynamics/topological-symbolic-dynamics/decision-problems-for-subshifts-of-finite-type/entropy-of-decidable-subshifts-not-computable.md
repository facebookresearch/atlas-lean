# Entropy of decidable f-irreducible subshifts is not computable when the sum of f(n)/n² diverges

If a computable nondecreasing function $f$ has $\sum_n f(n)/n^2 = +\infty$, the entropies of nonempty decidable $f$-irreducible subshifts are exactly the nonnegative $\Pi_1$-computable reals, and no algorithm computes the entropy of these subshifts.

Let $d \ge 1$ and let $\Sigma \subseteq \mathcal{A}^{\mathbb{Z}^d}$ be a nonempty subshift over a finite alphabet, with language $\mathcal{L}(\Sigma)$ (the finite patterns that appear in some configuration) and $\mathcal{L}_n(\Sigma)$ its patterns on the cube $\{0, \dots, n-1\}^d$. Its *entropy* is

$$
h(\Sigma) = \lim_{n \to \infty} \frac{\log_2 \#\mathcal{L}_n(\Sigma)}{n^d} .
$$

- $\Sigma$ is *decidable* if $\mathcal{L}(\Sigma)$ is a decidable set of patterns; a decidable subshift is given to an algorithm by a decision procedure for its language.
- For $f\colon \mathbb{N} \to \mathbb{N}$, $\Sigma$ is *$f$-irreducible* if for all nonempty disjoint finite $\mathbb{U}, \mathbb{V} \subset \mathbb{Z}^d$ with $d(\mathbb{U}, \mathbb{V}) \ge f(\max(\delta(\mathbb{U}), \delta(\mathbb{V})))$, where $d(\mathbb{U}, \mathbb{V}) = \min_{u \in \mathbb{U},\, v \in \mathbb{V}} \|u - v\|_\infty$ and $\delta(\mathbb{U}) = \max_{u, u' \in \mathbb{U}} \|u - u'\|_\infty$, and all $u \in \mathcal{L}_{\mathbb{U}}(\Sigma)$, $v \in \mathcal{L}_{\mathbb{V}}(\Sigma)$, there is $x \in \Sigma$ with $x_{\mathbb{U}} = u$ and $x_{\mathbb{V}} = v$.
- A real $\alpha$ is *$\Pi_1$-computable* (upper semi-computable) if $\alpha = \inf_n \varphi(n)$ for a computable $\varphi\colon \mathbb{N} \to \mathbb{Q}$, and *computable* if some computable $\varphi$ has $|\alpha - \varphi(n)| \le 2^{-n}$ for all $n$.

**Theorem.** Let $d \ge 1$ and let $f\colon \mathbb{N} \to \mathbb{N}$ be computable and nondecreasing with

$$
\sum_{n=1}^{\infty} \frac{f(n)}{n^2} = +\infty .
$$

Then the entropies of nonempty decidable $f$-irreducible $d$-dimensional subshifts are exactly the nonnegative $\Pi_1$-computable reals, and no algorithm computes the entropy of these subshifts (Main Theorem, item 2, of the source, which summarizes its Section 3). Every such entropy is $\Pi_1$-computable (Proposition 3); conversely, every $\Pi_1$-computable real $\alpha > 0$ is the entropy of a decidable $f$-irreducible one-dimensional subshift (Theorem 3.7), and of a $d$-dimensional one (Section 3.3.11), while $0$ is the entropy of a one-point subshift. Since some $\Pi_1$-computable reals are not computable, no algorithm computes the entropy of these subshifts.

## Depends on

- [Subshifts of finite type on a finitely generated group](subshifts-of-finite-type-on-groups.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Independent-line extensions preserve subshift entropy](../topological-entropy/independent-line-extensions-preserve-entropy.md)

## Expansion


The infimum formula for cube-pattern counts gives the upper semicomputability of the entropy of a nonempty decidable subshift. For the converse, Theorem 3.7 constructs a one-dimensional bounded-density subshift with prescribed positive $\Pi_1$-computable entropy; the construction and its decidability, $f$-irreducibility, and entropy estimates remain to be expanded. The independent-line lemma supplies the entropy identity for the passage to higher dimensions in Section 3.3.11, leaving the checks that the extension preserves decidability and $f$-irreducibility. Realizing a noncomputable $\Pi_1$-computable real then rules out an entropy algorithm for the class.

## Sources

- S. Gangloff and B. Hellouin de Menibus, "Effect of quantified irreducibility on the computability of subshift entropy", Discrete and Continuous Dynamical Systems 39 (2019), no. 4, 1975–2000, https://doi.org/10.3934/dcds.2019083; read in arXiv:1602.06166v3 (the Main Theorem in the introduction, Definition 2.1 and the definitions of computable and $\Pi_1$-computable reals and decidable subshifts in Section 2, Proposition 3, Theorems 3.5, 3.6 and 3.7 and Section 3.3.11 of arXiv:1602.06166v3).
