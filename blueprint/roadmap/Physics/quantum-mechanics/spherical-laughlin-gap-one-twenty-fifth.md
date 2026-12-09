# Spherical Laughlin gap bound with coefficient one twenty-fifth, as a statement

For integers $N\geq2$ and flux $Q=3(N-1)$, let $\psi$ be an antisymmetric complex tensor on $\{0,\ldots,Q\}^N$. At each particle pair $i<j$ and index $0\leq p<2Q-1$, form its contraction in positions $i,j$ against $b_{Qp}(x,y)$, which is zero except when $x+y=p+1$, and otherwise is $(x-y)\sqrt{[Q]_x[Q]_y p!/(Q[2Q-2]_p x!y!)}/\sqrt2$. Here $[m]_k$ is the falling factorial. Let $\mathcal E_Q(\psi)$ be the sum of the squared norms of all these contractions over the remaining particle indices. The vector $L_Q$ has component at $a$ equal to the coefficient of $\prod_i u_i^{Q-a_i}v_i^{a_i}$ in $\prod_{i<j}(u_iv_j-u_jv_i)^3$, divided by $\prod_i\sqrt{\binom Q{a_i}}$. This is the statement that, for some $N_0\geq2$ and every $N\geq N_0$, $\mathcal E_Q(\psi)\geq(1/25)\inf_{c\in\mathbb C}\sum_a|\psi(a)-cL_Q(a)|^2$ for every such $\psi$.

Lemm, Nachtergaele, Warzel and Young (2026, Section 1) called the question "to prove the positivity of the excitation gap above the ground state uniformly in the system size" a famous open problem for fractional quantum Hall systems, known as Haldane's conjecture. They recalled that a uniform spectral gap had been proved for truncated pseudopotential Hamiltonians and wrote that "establishing the full conjecture even with the new methods presented here would require considerable further work". The statement here is a gap bound of this kind for the coefficient-one $V_1$ interaction above the Laughlin state at filling $1/3$ on the sphere. A proof of the statement here has been claimed in an OpenAI preprint, "A Fock-space inequality and the Laughlin spectral gap" (24 September 2026).

## Proof depends on

- [Spherical Laughlin Fock-space operator gap, as a statement](spherical-laughlin-fock-operator-gap.md), since $1/25$ is strictly below the Fock constant after matching sectors.

## Expansion

Prove the norm and energy transport separately from the polynomial kernel identification. For the latter, use the equivalence between zero pair energy and divisibility by the pair brackets cubed, together with the exact degree constraint and nonzero Laughlin vector. Apply the linked Fock inequality and spectral restriction to get the squared distance from that identified line.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.LaughlinGap.thm_main` in the challenge file [lean/ComparatorChallenges/LaughlinGap.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LaughlinGap.lean#L73-L79), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LaughlinGap.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/269.md)
- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>: abstract and Section 1; read in the arXiv version, <https://arxiv.org/abs/2507.18814v1>.
- OpenAI, *A Fock-space inequality and the Laughlin spectral gap* (24 September 2026, released in the openai/math repository), Corollary 1.2, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf). The source is a preprint; no published version is listed.
