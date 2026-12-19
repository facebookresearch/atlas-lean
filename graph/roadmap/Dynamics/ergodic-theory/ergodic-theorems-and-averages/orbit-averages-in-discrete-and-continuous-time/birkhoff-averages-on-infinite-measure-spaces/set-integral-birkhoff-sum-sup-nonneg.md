# Maximal ergodic lemma for an arbitrary invariant measure

Let $\mu$ be a measure on a measurable space $X$, with no finiteness assumption, let $T : X \to X$ be measurable and preserve $\mu$, that is, the image measure of $\mu$ under $T$ is $\mu$, and let $g : X \to \mathbb{R}$ be $\mu$-integrable. For $n \ge 0$ write $S_n g(x) = \sum_{k=0}^{n-1} g(T^k x)$, so that $S_0 g = 0$, and let

$$D = \{x \in X : \sup_{n \ge 0} S_n g(x) > 0\} = \{x \in X : S_n g(x) > 0 \text{ for some } n \ge 1\},$$

where the supremum is taken in the extended real numbers. Then

$$\int_D g \, d\mu \ge 0,$$

where $\int_D$ is the [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) against the restriction of $\mu$ to $D$.
