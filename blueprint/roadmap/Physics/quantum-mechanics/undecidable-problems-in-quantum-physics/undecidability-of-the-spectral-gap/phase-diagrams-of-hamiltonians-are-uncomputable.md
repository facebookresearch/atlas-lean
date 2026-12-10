# Phase diagrams of translation-invariant Hamiltonians are uncomputable

There is an explicit one-parameter continuous family of translation-invariant nearest-neighbor Hamiltonians on the square lattice in which each parameter value gives one of two phases, gapped or gapless, yet no algorithm determines which, even for computable parameters in a set of positive measure.

**Theorem (Bausch, Cubitt and Watson).** For any Turing machine $M$ one can construct explicitly a dimension $d$, $d^2\times d^2$ matrices $a,a',b,c,c'$ and a $d\times d$ matrix $m$ such that $a$, $c$ and $m$ are diagonal with integer entries, $a'$ is Hermitian with entries in $\mathbb Z+\tfrac1{\sqrt2}\mathbb Z$, $b$ has integer entries and $c'$ is Hermitian with integer entries, and such that for every $\varphi\in\mathbb R$ and every $0\le\beta\le1$ the interactions

$$
h_{\mathrm{col}}=c+\beta c',\qquad h_{\mathrm{row}}(\varphi)=a+\beta\bigl(a'+e^{i\pi\varphi}b+e^{-i\pi\varphi}b^\dagger\bigr)
$$

satisfy $\|h_{\mathrm{row}}(\varphi)\|\le2$ and $\|h_{\mathrm{col}}\|\le1$. These norm bounds are the only statement made for the whole closed range of $\beta$. The phase statements below concern the [translation-invariant nearest-neighbor Hamiltonian](translation-invariant-lattice-hamiltonians.md) $H(\varphi)$ on the square lattice defined by these interactions for the coupling $\beta$ fixed by the construction, a rational number with $0<\beta\le1$ that can be chosen arbitrarily small; $H(\varphi)$ is continuous in $\varphi$. At $\beta=0$ the interactions $h_{\mathrm{row}}=a$ and $h_{\mathrm{col}}=c$ do not depend on $\varphi$, so the phase there cannot depend on the input, and the coupling must be nonzero. Let $O_{A/B}=L^{-2}\sum_{i\in\Lambda(L)}m_i$. For $\eta\in\mathbb N$:

1. if $M$ halts on input $\eta$, there is $\ell\ge1$ such that for every $\varphi\in[2^{-\eta},2^{-\eta}+2^{-\eta-\ell})$ the family $H(\varphi)$ is [gapless](gapped-family-of-lattice-hamiltonians.md), its ground state has algebraically decaying correlations, and for all sufficiently large $L$ every ground state $|\Psi_B\rangle$ of $H^{\Lambda(L)}(\varphi)$ has $\langle\Psi_B|O_{A/B}|\Psi_B\rangle=0$;
2. if $M$ does not halt on input $\eta$, then for every $\varphi\in[2^{-\eta},2^{-\eta}+2^{-\eta-1})$ the family $H(\varphi)$ is gapped, with a unique product ground state $|\Psi_A\rangle$ and $\langle\Psi_A|O_{A/B}|\Psi_A\rangle=1$.

This replaces two features of the source's Theorem 2.1 as printed, which takes $\varphi\in[2^{-\eta},2^{-\eta}+2^{-\eta-\ell})$ before introducing "for some $\ell\ge1$" and concludes "for all eigenstates $|\Psi_B\rangle$ with energy $\langle\Psi_B|H^\Lambda(\varphi)|\Psi_B\rangle\le1$ it holds that $\langle\Psi_B|O_{A/B}|\Psi_B\rangle=0$". That absolute cutoff fails at every size: the trivial product state $|0\rangle^{\otimes\Lambda}$ is an eigenvector of energy $0$ for every parameter, halting ones included, with $\langle O_{A/B}\rangle=1$ (Section 2.7, eqs. (9)–(11)). The page states instead the ground-state conclusion the source gives in Sections 2.7 and 3, with the quantifiers its proof supports: its proof makes the spectral properties robust on an interval of length $2^{-\eta-\ell}$ for large enough $\ell$ (end of the proof of Theorem F.6), and Section 3 states that in the $B$ phase all ground states have $\langle O_{A/B}\rangle=0$. The trivial product state is a zero-energy eigenstate in both cases (proof of Theorem F.6) and has $\langle O_{A/B}\rangle=1$ (Section 2.7); in the halting case the lowest energy of the encoded part only tends to $-\infty$ (Lemma F.5), so on small lattices the product state can be a ground state, which is why the clause holds for sufficiently large $L$. Taking $M$ universal, the phase of $H(\varphi)$ is not computable from $\varphi$. Moreover (Corollary 2.2), for every $\varphi\in[0,1]$, $H(\varphi)$ is either in a phase with a product ground state and spectral gap at least $1$ or in a gapless phase with algebraic decay of correlations, the two being distinguished by the expectation of $O_{A/B}$, and there is a set $S\subset[0,1]$ of positive Borel measure such that determining the phase of $H(\varphi)$ is uncomputable even for computable $\varphi\in S$.

Informally, the phase diagram of $H(\varphi)$ as a function of the single parameter $\varphi$ is uncomputable. Unlike the spectral gap results, which vary the interactions with a discrete input $n$, the parameter here enters continuously through the phases $e^{\pm i\pi\varphi}$.

## Depends on

- [Translation-invariant nearest-neighbor lattice Hamiltonians](translation-invariant-lattice-hamiltonians.md)
- [Gapped family of lattice Hamiltonians](gapped-family-of-lattice-hamiltonians.md)
- [Gapless family of lattice Hamiltonians](gapless-family-of-lattice-hamiltonians.md)
- [Hypercubic lattice $\mathbb{Z}^d$](../../../../GraphTheory/graph-families-and-operations/hypercubic-lattice-graphs/hypercubic-lattice.md)
- [Halting of a code on an input](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/halts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Quantum phase estimation](../../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)
- [Solovay–Kitaev compilation of bounded-width circuits](../../../../QuantumInformation/quantum-error-correction/universal-gate-sets/solovay-kitaev-theorem.md)
- [Solovay-Kitaev theorem](../../../../QuantumInformation/quantum-operations/solovay-kitaev-gate-compilation/solovay-kitaev-theorem.md)

## Expansion

Exact phase estimation would need gates depending on the binary length of $\varphi$, which is not continuous in $\varphi$, so the construction performs quantum phase estimation approximately, with the gates it needs approximated in a fixed gate set by the Solovay–Kitaev algorithm (Lemma B.5), and then runs a universal Turing machine on the extracted input; a translation-invariant history-state Hamiltonian (Gottesman and Irani) encodes this computation. Instead of the aperiodic tiling used for the spectral gap, the proof couples this Hamiltonian to the one-dimensional marker Hamiltonian of Bausch, Cubitt, Lucia and Perez-Garcia, which partitions chains into segments just long enough for the machine to halt, and shows that the marker construction tolerates the phase-estimation error. A classical tiling Hamiltonian partitions the two-dimensional lattice into a uniform grid of squares, in each of which a classical Turing machine computes the energy correction that offsets that error. Finally an Ising-type coupling splits the local space into $\mathcal H_A\oplus\mathcal H_B$, so that the low-energy spectrum lies in the gapped product phase $A$ or the critical phase $B$. What decides this is not the energy density alone but the bounds of Lemma F.5: the lowest energy of the encoded Hamiltonian is at least $1$ for every lattice size when the machine does not halt, so the trivial product state with gap $1$ remains, and tends to $-\infty$ when it halts, pulling the dense spectrum below it (proof of Theorem F.6). Quantum phase estimation and the Solovay–Kitaev theorem are linked above; the machine-specific parts still to be written are the phase-estimation quantum Turing machine with approximated gates, the history-state Hamiltonian of Theorem C.3, the marker Hamiltonian and its tolerance of the phase-estimation error, and the encoding of Turing machines in tilings, and a good expansion links pages for them.

## Sources

- J. Bausch, T. S. Cubitt and J. D. Watson, "Uncomputability of phase diagrams", *Nature Communications* 12, 452, 2021, doi:[10.1038/s41467-020-20504-6](https://doi.org/10.1038/s41467-020-20504-6); read in arXiv:1910.01631v2 ([arXiv](https://arxiv.org/abs/1910.01631v2)), whose numbering is used: Theorem 2.1, Corollaries 2.2 and 2.3, Definitions A.1–A.3 (gapped, gapless, continuous family), Sections 2.7 and 3, Lemma F.5 and Theorem F.6 with its proof, Lemma B.5 (Solovay–Kitaev machine), Theorem C.3 (QPE history-state Hamiltonian) and Corollary E.5 (one-dimensional marker Hamiltonian).
