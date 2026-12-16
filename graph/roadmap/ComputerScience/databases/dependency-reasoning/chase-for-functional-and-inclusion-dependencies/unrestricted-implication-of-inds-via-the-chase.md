# Unrestricted implication of inclusion dependencies via the chase

Fix a countably infinite value domain, and write $\Sigma \models_\infty \sigma$ when a set $\Sigma$ of inclusion dependencies
implies an inclusion dependency $\sigma$ [without restriction](../../dependencies-and-the-chase/implies.md) over it, that is, over all instances, whose
relations may be infinite. As on the [chase page](the-chase-for-inclusion-dependencies.md), every member of $\Sigma$ has arity at least $1$.
For $\sigma = R[i_1, \dots, i_k] \subseteq P[j_1, \dots, j_k]$
let $S_\sigma = \{R(x_1, \dots, x_{\mathrm{ar}(R)})\}$ with distinct variables. Then $\Sigma \models_\infty \sigma$ if and only if
the result of a chase sequence of $S_\sigma$ under $\Sigma$ satisfies $\sigma$:

$$\Sigma \models_\infty \sigma \iff \mathrm{Chase}(S_\sigma, \Sigma) \models \sigma ,$$

and this holds for the result of every finite and of every infinite chase sequence.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community/blob/fa6210bfde63ec9408aebd2dd95c2e35af4edb40/pdm-public.pdf>, definition of $S_\sigma$ and Lemma 11.10 (p. 82).
