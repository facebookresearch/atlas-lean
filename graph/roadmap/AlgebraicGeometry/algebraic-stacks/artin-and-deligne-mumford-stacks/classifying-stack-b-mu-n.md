# Classifying stack Bμₙ: algebraicity, and a non-étale point in characteristic p

Let $k$ be a field, let $n \ge 1$ be an integer, and let $\mu_n = \operatorname{Spec}(k[t]/(t^n - 1))$ be the $k$-group scheme of $n$-th roots of unity, which is flat and of finite presentation over $k$. Let $B\mu_n = [\operatorname{Spec}(k)/\mu_n]$ be the classifying stack of fppf $\mu_n$-torsors over $(\mathrm{Sch}/k)_{\mathrm{fppf}}$.

**Theorem.**

1. $B\mu_n$ is an algebraic stack over $k$, since $\mu_n \to \operatorname{Spec}(k)$ is flat and of finite presentation (`Tag 06PL`).
2. If $\operatorname{char}(k) = p > 0$ and $\mathcal{X} = [\operatorname{Spec}(k)/\mu_{p,k}]$, the representable morphism $\operatorname{Spec}(k) \to \mathcal{X}$ is not étale: its base change $\mu_{p,k} = \operatorname{Spec}(k) \times_{\mathcal{X}} \operatorname{Spec}(k) \to \operatorname{Spec}(k)$ is a morphism from a nonreduced scheme to the spectrum of a field (`Tag 0CIK`).

## Depends on

- [Classifying stack of a group algebraic space and fppf torsors](../fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Algebraicity of classifying stacks BG for flat finitely presented group spaces](algebraicity-of-classifying-stacks-bg.md)

## Proof depends on

- [Algebraicity of classifying stacks BG for flat finitely presented group spaces](algebraicity-of-classifying-stacks-bg.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 06PL](https://stacks.math.columbia.edu/tag/06PL)) and Section 101.35 ([Tag 0CIK](https://stacks.math.columbia.edu/tag/0CIK)).
