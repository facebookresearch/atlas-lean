# Normal fine ultrafilter on $P_\kappa(\lambda)$

Let $\kappa \le \lambda$ be cardinals and let $P_\kappa(\lambda) = \{x \subseteq \lambda : |x| < \kappa\}$ be the set of [subsets of $\lambda$ of size less than $\kappa$](../../infinitary-combinatorics/clubs-stationary-sets-and-normal-ideals/subsets-of-lambda-of-size-less-than-kapp.md). For $x \in P_\kappa(\lambda)$ write $\hat x = \{y \in P_\kappa(\lambda) : x \subseteq y\}$. Following Schlicht, who includes $\kappa$-completeness in fineness (other texts keep it as a separate condition), an ultrafilter $U$ on $P_\kappa(\lambda)$ is

1. *fine* if it is $\kappa$-complete (the intersection of fewer than $\kappa$ members of $U$ belongs to $U$) and $\hat x \in U$ for every $x \in P_\kappa(\lambda)$; and
2. *normal* if it is fine and every function $f : X \to \lambda$ with $X \in U$ and $f(x) \in x$ for all $x \in X$ is constant on a set $Y \subseteq X$ with $Y \in U$.

Normality is equivalent, for a fine ultrafilter, to closure under diagonal intersections $\triangle_{i < \lambda} X_i = \{x \in P_\kappa(\lambda) : x \in \bigcap_{i \in x} X_i\}$ of $\lambda$-sequences of members of $U$.

## Depends on

- [Subsets of $\lambda$ of size less than $\kappa$](../../infinitary-combinatorics/clubs-stationary-sets-and-normal-ideals/subsets-of-lambda-of-size-less-than-kapp.md)

## Sources

- P. Schlicht, *Lecture notes: Advanced topics in mathematical logic* (forcing and large cardinals), University of Bonn, summer semester 2016, version of May 4, 2016, <https://www.math.uni-bonn.de/ag/logik/teaching/2016SS/Advanced%20topics/2016%20Lecture%20notes%20on%20forcing.pdf>: §1.1, Definitions 1.1.1, 1.1.2, 1.1.4 and 1.1.5 and Lemma 1.1.8 (the equivalence with closure under diagonal intersections).
