# Sharp symmetric Mahler volume-product bound

Let $n\geq1$ and let $K\subseteq\mathbb R^n$ be compact, convex, symmetric about the origin and have nonempty interior. Write $K^\circ=\{y:\sum_{i=1}^n y_ix_i\leq1\text{ for every }x\in K\}$ for its polar body, and $|K|$, $|K^\circ|$ for their coordinate Lebesgue volumes.

Mahler's conjecture asserts that $|K|\,|K^\circ|\geq4^n/n!$ for every such $K$ and every $n\ge1$.

## Remarks

**The source's version.** Iriyeh and Shibata state: "Any $K\in\mathcal{K}_{0}^{n}$ satisfies that $\mathcal{P}(K)=\lvert K\rvert\,\lvert K^{\circ}\rvert\geq\frac{4^{n}}{n!}$." (Section 1.1, "Conjecture (Symmetric Mahler's conjecture; [12])"), where "$\mathcal{K}^{n}_{0}$" is "the set of all $K\in\mathcal{K}^{n}$ which are centrally symmetric" and a convex body is "a compact convex set in $\mathbb{R}^{n}$ with nonempty interior" (Section 1.1). The source adds: "This is trivial for $n=1$ and was proved by Mahler himself for $n=2$ [11]." and "However, the case where $n\geq 3$ is still widely open." (Section 1.1), and proves the three-dimensional case: "For any three dimensional centrally symmetric convex body $K\in\mathcal{K}_{0}^{3}$, we have $\lvert K\rvert\,\lvert K^{\circ}\rvert\geq\frac{32}{3}$, with equality if and only if either $K$ or $K^{\circ}$ is a parallelepiped." (Theorem 1.1).

Artstein-Avidan, Karasev and Ostrover relate the conjecture to symplectic capacities of the products $K\times K^\circ\subset\mathbb R^n_q\times\mathbb R^n_p$: "For every centrally symmetric convex body $K\in{\cal K}_{s}({\mathbb{R}}_{q}^{n})$, $c_{{}_{\rm HZ}}(K\times K^{\circ})=4.$" (Theorem 1.7), where $c_{\rm HZ}$ is the Hofer–Zehnder capacity, and "The symplectic isoperimetric conjecture implies the Mahler conjecture." (Theorem 1.6), for the conjecture "raised by Viterbo" (Section 1.3). Haim-Kislev and Ostrover "present a counterexample to Viterbo's volume-capacity conjecture. This implies, in particular, that in contrast with a well-known conjecture, symplectic capacities do not coincide on the class of convex domains in the classical phase space." (abstract).

OpenAI's manuscript "The symmetric Mahler conjecture and its equality cases" (September 22, 2026) states: "We resolve the symmetric Mahler conjecture positively, including its equality classification. Every origin-symmetric convex body in $\mathbb R^n$ has volume product at least $4^n/n!$, with equality exactly for invertible linear images of Hanner polytopes." (abstract), and its manuscript "Symplectic Balls in Symmetric Polar Products" (September 22, 2026) states: "For every integer $n\ge2$ and every origin-symmetric convex body $K\subset\mathbb R^n$, we prove that the Gromov width of $\operatorname{int}K\times\operatorname{int}K^\circ$ is $4$. We construct smooth symplectic embeddings of standard balls of every capacity $0<c<4$ into this polar product. Volume preservation then resolves the symmetric Mahler conjecture positively in every dimension." (abstract). The sources are unrefereed preprints.

## Depends on
- [Polar set](../../../Analysis/convex-analysis-and-variations/polar-sets/polar-set.md).

The coordinate dot product and measure must agree with their Euclidean model; symmetry and interior nonemptiness put the origin in the interior.

## Proof depends on
A sharp factorial-normalized lower bound, not merely an absolute positive base smaller than $4$.

## Expansion
Expose the dimension-dependent lower-bound argument and check its base case and volume transformations. Separate the lower bound from classification of the equality cases.

## Sources

- H. Iriyeh and M. Shibata, "Symmetric Mahler's conjecture for the volume product in the 3-dimensional case", *Duke Math. J.* 169 (2020), 1077–1134, <https://doi.org/10.1215/00127094-2019-0072>. Locators and quotations are those of arXiv:1706.01749v3, <https://arxiv.org/abs/1706.01749>.
- K. Mahler, "Ein Minimalproblem für konvexe Polygone", *Mathematica (Zutphen) B* 7 (1939), 118–127, for the case $n=2$, as cited by Iriyeh and Shibata ([11]); and K. Mahler, "Ein Übertragungsprinzip für konvexe Körper", *Časopis Pěst. Mat. Fys.* 68 (1939), 93–102, for the conjecture, as cited by them ([12]).
- S. Artstein-Avidan, R. Karasev and Y. Ostrover, "From symplectic measurements to the Mahler conjecture", *Duke Math. J.* 163 (2014), 2003–2022, <https://doi.org/10.1215/00127094-2794999>. Locators and quotations are those of arXiv:1303.4197v2, <https://arxiv.org/abs/1303.4197>.
- P. Haim-Kislev and Y. Ostrover, "A counterexample to Viterbo's conjecture", *Ann. of Math.* 203 (2026), 603–622, <https://doi.org/10.4007/annals.2026.203.2.5>. Quotation from the abstract of arXiv:2405.16513v3, <https://arxiv.org/abs/2405.16513>.
- OpenAI, "The symmetric Mahler conjecture and its equality cases", manuscript dated September 22, 2026, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf> (unrefereed).
- OpenAI, "Symplectic Balls in Symmetric Polar Products", manuscript dated September 22, 2026, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Symplectic-Balls-in-Symmetric-Polar-Products-September-22-2026/paper.pdf> (unrefereed).
