# Signals as partitions and strengthened comparisons

Let $\Omega$ be a nonempty finite set of states. A *signal* is a finite partition $\pi$ of $\Omega \times [0, 1]$ into nonempty sets, its *realizations*, each of whose sections $\{x : (\omega, x) \in s\}$ is Lebesgue measurable. The *join* $\pi \vee \pi'$ of signals $\pi$ and $\pi'$ is the signal whose realizations are the nonempty intersections of a realization of $\pi$ with a realization of $\pi'$, and $\underline\pi = \{\Omega \times [0, 1]\}$ is the trivial signal.

For a relation $\mathcal P$ on signals, its *strengthening* $\overline{\mathcal P}$ is defined by $\pi\, \overline{\mathcal P}\, \pi'$ if $(\pi \vee \hat\pi)\, \mathcal P\, (\pi' \vee \hat\pi)$ for every signal $\hat\pi$. For relations, $\mathcal P \subseteq \mathcal P'$ means that $\pi\, \mathcal P\, \pi'$ implies $\pi\, \mathcal P'\, \pi'$. Then for all relations $\mathcal P$, $\mathcal P'$ and $\mathcal Q$ on signals:

1. $\overline{\mathcal P} \subseteq \mathcal P$, $\overline{\overline{\mathcal P}} = \overline{\mathcal P}$, and $\mathcal P \subseteq \mathcal P'$ implies $\overline{\mathcal P} \subseteq \overline{\mathcal P'}$;
2. if $\overline{\mathcal Q} \subseteq \mathcal P \subseteq \mathcal Q$, then $\overline{\mathcal P} = \overline{\mathcal Q}$.

## Expansion

Statement prerequisites:

None: the page introduces every object it uses.

Proof prerequisites:

None: the argument is self-contained.

## Sources

- B. Brooks, A. Frankel and E. Kamenica, "Comparisons of signals", *American Economic Review* 114(9) (2024), 2981–3006, <https://doi.org/10.1257/aer.20230430>: Section I (pp. 2984–2985: signals, realizations, the join, and inclusion of relations), Section IV (pp. 2993–2994: strengthening and its properties (i)–(iii)) and Lemma 1 (p. 2995).
