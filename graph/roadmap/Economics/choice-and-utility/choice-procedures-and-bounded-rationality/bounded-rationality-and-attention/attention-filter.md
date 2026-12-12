# Attention filter

An attention filter is a consideration-set map with one stability property: deleting an alternative the decision maker did not notice leaves what she notices unchanged.

**Setting.** $X$ is a finite set and $\mathcal{X}$ the collection of its nonempty subsets.

**Definition (Attention filter).** A consideration map $\Gamma:\mathcal{X}\to\mathcal{X}$ with $\Gamma(S)\subseteq S$ is an attention filter if for every $S\in\mathcal{X}$ and $x\in S$

$$
x\notin\Gamma(S)\ \Longrightarrow\ \Gamma(S\setminus\{x\})=\Gamma(S).
$$

**Conventions.**

- $S\setminus\{x\}$ is nonempty whenever $x\notin\Gamma(S)$, because $\Gamma(S)$ is nonempty and contained in $S\setminus\{x\}$.
- Full attention $\Gamma(S)=S$ is an attention filter, as is, for each integer $k\ge1$, the map keeping the $k$ highest-ranked items of $S$ under a fixed linear order (all of $S$ when $|S|\le k$).
- A choice with limited attention is $c(S)=$ the $\succ$-best element of $\Gamma(S)$ for a strict linear order $\succ$ and an attention filter $\Gamma$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Revealed Attention](https://doi.org/10.1257/aer.102.5.2183) — Masatlioglu, Y., Nakajima, D. and Ozbay, E. Y. (2012), American Economic Review 102, 2183–2205.
