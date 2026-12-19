# Lleras–Masatlioglu–Nakajima–Ozbay limited consideration

When considering an alternative in a large menu implies considering it in every smaller menu containing it, choice from the best considered alternative is characterized by acyclicity of a revealed relation built from nested menus.

**Setting.** $X$ is finite and $c$ selects $c(S)\in S$ for each nonempty $S\subseteq X$. A consideration map $\Gamma$ with nonempty $\Gamma(S)\subseteq S$ is a competition filter if $x\in\Gamma(T)$ and $x\in S\subseteq T$ imply $x\in\Gamma(S)$. Define $xPy$ if $x\ne y$ and there are $S\subseteq T$ with $y\in S$, $x=c(S)$ and $y=c(T)$.

**Theorem (Lleras, Masatlioglu, Nakajima and Ozbay 2017).** There are a strict linear order $\succ$ and a competition filter $\Gamma$ with $c(S)$ the $\succ$-best element of $\Gamma(S)$ for all $S$ if and only if $P$ is acyclic (the revealed-preference form of their WARP with limited consideration).

**Proof.** Necessity: if $xPy$ via $S\subseteq T$, then $y\in\Gamma(T)$, so $y\in\Gamma(S)$, and $x=c(S)$ gives $x\succ y$. Sufficiency: let $\succ$ extend the transitive closure of $P$ and set $\Gamma(S)=\{c(S)\}\cup\{y\in S:\ y=c(T)\text{ for some }T\supseteq S\}$. This is a competition filter, since membership is inherited by subsets containing the element. For $y\in\Gamma(S)$ with $y\ne c(S)$, $c(S)Py$, so $c(S)$ is $\succ$-best in $\Gamma(S)$.

## Depends on

- [Attention filter](attention-filter.md)

## Proof depends on

None.

## Sources

- [When more is less: Limited consideration](https://doi.org/10.1016/j.jet.2017.04.004) — Lleras, J. S., Masatlioglu, Y., Nakajima, D. and Ozbay, E. Y. (2017), Journal of Economic Theory 170, 70–85.
