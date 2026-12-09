# Some tag system with deletion number 2 and appendants of length 1 to 3 has an undecidable halting problem

There is a [tag system](tag-systems-and-cyclic-tag-systems.md) $T$ over a finite alphabet $\mathcal{A}$ that deletes $2$ letters at each step and whose appendants $\omega_a$ satisfy $1 \leq |\omega_a| \leq 3$ for every letter $a \in \mathcal{A}$, such that the set of words $\alpha \in \mathcal{A}^*$ on which $T$ [halts](halting-of-a-tag-system.md) is not decidable.

The page assumes that words over $\mathcal{A}$ are coded by natural numbers through a coding computable in both directions: the code of a word is computable from the word, and from a number one can compute whether it codes a word and, if it does, the word. A set of words is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 5.** *There is a tag system with $\beta = 2$, $\varepsilon = 3$, $\varepsilon^- = 1$, whose halting problem is unsolvable.*" (p. 70). Its terms are given on pp. 65–66: "A tag system is determined by a finite set of rules: $T_i \colon s_i \longrightarrow E_i$, $i = 1, \dots, \varrho$, such that if the first symbol of a string is $s_i$, then the first $\beta$ symbols are removed and the string $E_i$ is appended at the end. Since the system is monogenic, $s_i \neq s_j$ when $i \neq j$. If the alphabet contains $\sigma$ symbols, then $\varrho \leqq \sigma$." and "Let $\varepsilon_i$ be the length of $E_i$, $\varepsilon$ be the maximum and $\varepsilon^-$ be the minimum of $\varepsilon_i$." (p. 65); "A system halts on a given string $S$ if $S$ ever leads to a string $Q$ whose length $|Q| < \beta$, or to which no rule in the given system is applicable. The halting problem is to give a general method to decide, for each given string from the alphabet of the system, whether the system halts on the string." (pp. 65–66); "If we follow POST [3] in requiring $\varrho = \sigma$ for tag systems, and analogously $\varrho = \sigma^\beta$ for lag systems, then, since there are only finitely many strings of length less than $\beta$, a positive solution of the derivability problem yields one for the halting problem, and a negative solution of the latter yields one for the former. In permitting $\varrho < \sigma$ or $\sigma^\beta$, we do not have such a simple connection between the two problems. We shall confine ourselves to the more restricted tag and lag systems." (p. 66). The source fixes no coding of words; the page adds the coding above.

Bokov, citing the source, states: "Moreover, Wang [15] showed that this holds even for some tag system $T$ with $d = 2$ and $1 \leq |\omega_i| \leq 3$ for all $1 \leq i \leq m$." (p. 5), after "**Theorem 3.2** (Minsky, [11]). *There is a tag system $T$ for which the halting problem is undecidable.*" (p. 5).

## Depends on

- [Tag systems and cyclic tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Halting of a tag system](halting-of-a-tag-system.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- H. Wang, "Tag systems and lag systems", *Mathematische Annalen* 152(1):65–74, 1963, [doi:10.1007/BF01343730](https://doi.org/10.1007/BF01343730); read in the published pages, in the Göttingen State and University Library's [digitization of volume 152](https://gdz.sub.uni-goettingen.de/id/PPN235181684_0152): the introduction and Section 1, pp. 65–66 (tag systems, the constants $\beta$, $\varepsilon$, $\varepsilon^-$, halting and the restriction $\varrho = \sigma$), and Section 4, Theorem 5 and its proof, pp. 70–73.
- G. V. Bokov, "Undecidability of the problem of recognizing axiomatizations for propositional calculi with implication", *Logic Journal of the IGPL* 23(2):341–353, 2015, [doi:10.1093/jigpal/jzu047](https://doi.org/10.1093/jigpal/jzu047); read as [arXiv:1407.7010v1](https://arxiv.org/abs/1407.7010v1), the only arXiv version, titled there "Undecidability of the problem of recognizing axiomatizations for implicative propositional calculi", whose page and theorem numbers are used here: Section 3.1, Theorem 3.2 and the remark on Wang's tag system, p. 5.
