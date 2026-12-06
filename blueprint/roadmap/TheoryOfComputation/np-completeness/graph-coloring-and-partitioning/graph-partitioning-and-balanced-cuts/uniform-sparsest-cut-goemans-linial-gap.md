# Does the Goemans–Linial relaxation of uniform sparsest cut have integrality gap at least $c\sqrt{\log n}/(\log\log n)^3$?

For a symmetric nonnegative real capacity matrix $C$ of order $n\ge2$ with zero diagonal, define $\operatorname{OPT}(C)$ to be the infimum over nonempty proper subsets $S$ of the sum of capacities crossing the cut divided by $|S|(n-|S|)$. Let $\operatorname{GL}(C)$ be the infimum of $\sum_{i<j} C_{ij}d_{ij}$ over $d_{ij}=\|x_i-x_j\|_2^2$ for $x_i\in\mathbb R^n$, satisfying all triangle inequalities and $\sum_{i<j}d_{ij}=1$. This is the statement that there exist $c>0$ and capacities $C_j$ of orders $n_j\ge2$ with $n_j\to\infty$ and $\operatorname{GL}(C_j)>0$ for every $j$, such that eventually $\operatorname{OPT}(C_j)/\operatorname{GL}(C_j)\ge c\sqrt{\log n_j}/(\log\log n_j)^3$.

Devanur, Khot, Saket and Vishnoi write that "Arora, Rao and Vazirani [2] showed that the standard semi-definite programming (SDP) relaxation of the Sparsest Cut problem with the triangle inequality constraints has an integrality gap of $O(\sqrt{\log n})$. They conjectured that the gap is bounded from above by a constant. In this paper, we disprove this conjecture (referred to as the ARV-Conjecture) by constructing an $\Omega(\log\log n)$ integrality gap instance" (abstract). Kane and Meka prove as their Theorem 1.3 that "The Goemans-Linial SDP relaxation for uniform sparsest cut has an integrality gap of at least $\exp(\Omega(\sqrt{\log\log n}))$" (Section 1.1), and write that "Understanding the performance of the Goemans-Linial SDP for uniform sparsest cut is an important open problem in approximation algorithms and metric embeddings" (abstract). A 2026 preprint claims a proof of the statement: OpenAI, "Near-square-root logarithmic integrality gaps for uniform sparsest cut", writes "We construct uniform sparsest-cut instances whose Goemans–Linial semidefinite integrality gap is at least $c\sqrt{\log n}/(\log\log n)^3$ along a sequence $n \to \infty$. The demand is one between every pair of distinct vertices, and the capacities are nonnegative real numbers. This matches the Arora–Rao–Vazirani upper bound up to a power of log log n" (abstract) and states as its Theorem 1.1 "There are an absolute constant $c > 0$ and capacity instances $C^{(j)}$ on $n_j \to \infty$ vertices, with $\mathrm{GL}(C^{(j)}) > 0$, such that $\mathrm{OPT}(C^{(j)})/\mathrm{GL}(C^{(j)}) \ge c\sqrt{\log n_j}/(\log\log n_j)^3$ for all sufficiently large $j$" (Section 1).

## Expansion

Statement prerequisites:

- Uniform unit-demand cut values, normalized squared-Euclidean metrics satisfying triangle inequalities, and positive relaxation value.

## Proof outline

A plan for a statement that no refereed source proves.

Write the negative-type metric and relaxation separately and prove the denominator is positive on the constructed sequence. Preserve the eventual quantifier along that sequence rather than an all-orders bound.

- Construction of the capacity sequence and simultaneous lower bound on integral cuts, feasible low SDP objective and positivity of the relaxation.

## Sources

- N. R. Devanur, S. A. Khot, R. Saket and N. K. Vishnoi, "Integrality gaps for sparsest cut and minimum linear arrangement problems", Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006), 537–546, <https://doi.org/10.1145/1132516.1132594>, abstract.
- D. M. Kane and R. Meka, "A PRG for Lipschitz functions of polynomials with applications to sparsest cut", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 1–10, <https://doi.org/10.1145/2488608.2488610>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1211.1109v1.
- D. M. Kane and R. Meka, "A PRG for Lipschitz Functions of Polynomials with Applications to Sparsest Cut", arXiv:1211.1109v1 (2012), abstract and Section 1.1, Theorem 1.3, <https://arxiv.org/abs/1211.1109v1>.
- OpenAI, "Near-square-root logarithmic integrality gaps for uniform sparsest cut" (September 24, 2026), preprint, abstract and Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Near-square-root-logarithmic-integrality-gaps-for-uniform-sparsest-cut-September-24-2026/Near-square-root-logarithmic-integrality-gaps-for-uniform-sparsest-cut-September-24-2026.pdf>.
