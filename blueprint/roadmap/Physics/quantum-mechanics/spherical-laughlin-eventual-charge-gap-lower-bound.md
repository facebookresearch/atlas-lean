# Eventual lower bound for the spherical Laughlin charge gap, as a statement

Let $\Delta_{\mathrm c}(Q,n)$ be the charge gap of the [spherical Laughlin sector energies](spherical-laughlin-sector-energies.md). This is the statement that there is a natural number $n_0\ge2$ such that for every natural number $n\ge n_0$, with $Q=3(n-1)$,

$$
\frac{n}{25(n-1)}\le\Delta_{\mathrm c}(Q,n).
$$

The quotient is real; the threshold applies only to this quantitative clause.

Lemm, Nachtergaele, Warzel and Young (2026, Section 1) called the question "to prove the positivity of the excitation gap above the ground state uniformly in the system size" a famous open problem for fractional quantum Hall systems, known as Haldane's conjecture. They recalled that a uniform spectral gap had been proved for truncated pseudopotential Hamiltonians and wrote that "establishing the full conjecture even with the new methods presented here would require considerable further work". One of their relations gives conditions under which the charge gap dominates the neutral gap (abstract). The statement here is an eventual lower bound for the charge gap of the coefficient-one $V_1$ interaction at filling $1/3$ on the sphere. A proof of the statement here has been claimed in an OpenAI preprint, "A Fock-space inequality and the Laughlin spectral gap" (24 September 2026).

## Depends on

- [Spherical Laughlin sector energies and gaps](spherical-laughlin-sector-energies.md)

## Proof depends on

- [Charge–neutral comparison](spherical-laughlin-charge-neutral-gap-comparison.md)
- [Spherical Laughlin Fock-space operator gap, as a statement](spherical-laughlin-fock-operator-gap.md)
- [Finite neutral-gap positivity](spherical-laughlin-neutral-gap-positive.md), to guarantee the orthogonal unit sector is nonempty.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the second conjunct of the statement `OAI.Laughlin.charge_neutral_gap` in [lean/OAI/Analysis/Laughlin/UniformGap.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/UniformGap.lean#L18-L27). It is not one of the repository's Comparator challenges.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/269.md)
- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>: abstract and Section 1, and Theorem 2.1(I), Lemma 2.3 and (2.10), which the OpenAI preprint cites for its charge–neutral comparison; read in the arXiv version, <https://arxiv.org/abs/2507.18814v1>.
- OpenAI, *A Fock-space inequality and the Laughlin spectral gap* (24 September 2026, released in the openai/math repository), Corollary 6.3, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf). The source is a preprint; no published version is listed.
