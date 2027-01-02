# Endpoint weak gradient of the centered disk maximal function, as a statement

In Euclidean $\mathbb R^2$, write $Mf(x)=\sup_{r>0}(\pi r^2)^{-1}\int_{B(x,r)}|f(y)|\,dy$ using nonnegative integrals and extended values. A weak gradient $g$ of a real function $f$ satisfies $\int f\,\partial_i\varphi=-\int g_i\varphi$ for each coordinate $i$ and every real smooth compactly supported test function $\varphi$. This is the statement that there exists a real $C\geq0$ such that for every integrable $f$ and every integrable weak gradient $g$, $Mf$ is finite almost everywhere and its real representative (zero on the infinite locus) is locally integrable and in $W^{1,1}_{\rm loc}$. There is a globally integrable weak gradient $G$ of that representative with $\int |G|\leq C\int |g|$, using Euclidean vector norms. Local Sobolev membership means local integrability of the function and of a weak gradient.

Kurka (2015) proved that the centered Hardy–Littlewood maximal operator satisfies $\operatorname{Var}Mf\leq C\operatorname{Var}f$ on the line, which "answers a question of Hajlasz and Onninen in the one-dimensional case". The endpoint bound for centered disks in the plane has been claimed in an OpenAI preprint, "An Endpoint Gradient Bound for the Centered Disk Maximal Operator" (26 September 2026).

## Depends on

- [Weak derivative](sobolev-embedding-theorem/is-weak-deriv.md)

## Proof depends on

- [Signed finite-band centered disk maximal gradient bound](signed-finite-band-centered-disk-gradient.md)

## Expansion

- Add pages, each with its source (the challenge file and the OpenAI preprint cited below), for the definitions this statement uses and for the intermediate results of the preprint's proof.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.CenteredDiskEndpoint.main_endpoint` in the challenge file [lean/ComparatorChallenges/DiskMaximal.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DiskMaximal.lean#L46-L57), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DiskMaximal.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/085.md)
- O. Kurka, *On the variation of the Hardy–Littlewood maximal function*, Ann. Acad. Sci. Fenn. Math. 40 (2015), 109–133, <https://doi.org/10.5186/aasfm.2015.4003>: abstract; read in [arXiv:1210.0496](https://arxiv.org/abs/1210.0496).
- OpenAI, *An Endpoint Gradient Bound for the Centered Disk Maximal Operator* (26 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-Endpoint-Gradient-Bound-for-the-Centered-Disk-Maximal-Operator-September-26-2026/article.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
