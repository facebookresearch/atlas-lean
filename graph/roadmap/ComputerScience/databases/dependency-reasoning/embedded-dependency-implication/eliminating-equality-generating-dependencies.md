# Eliminating equality-generating dependencies from an implication

Let each attribute $A$ of a typed universe take as value set the tagged copy $\mathbb{N} \times \{A\}$, so that
dependencies are finite objects coded by natural numbers. From a set $\Sigma$ of typed
[template and equality-generating dependencies](template-dependency.md) and a typed equality-generating dependency
$\sigma$ one can compute a set $\Sigma'$ of typed template dependencies and a total typed template dependency
$\sigma'$, where $\sigma'$ depends only on $\sigma$, such that $\Sigma \models \sigma$ if and only if
$\Sigma' \models \sigma'$, and $\Sigma \models_f \sigma$ if and only if $\Sigma' \models_f \sigma'$.

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Lemma 5 (p. 15), which the paper takes from C. Beeri and M. Y. Vardi, *A proof procedure for data dependencies*, technical report, Hebrew University of Jerusalem, 1980 (not read; unverified).
