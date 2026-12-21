# The SELFIES chain-derivation grammar

The chain layer of SELFIES is a context-free grammar whose nonterminals $\mathbf{X}_i$ record the bond budget of the active attachment site. Each atom symbol of the string selects one production, so a symbol sequence drives the derivation instead of being parsed.

Fix a nonempty finite atom-type universe $\mathcal{A}$ and a [valence budget](molecular-graphs-under-valence-constraints.md) $\nu : \mathcal{A} \to \mathbb{N}$, and write $\ell_{\max} = \max_{a \in \mathcal{A}} \nu(a)$. The definition also allows an empty universe, taking $\ell_{\max} = 0$ then. Choose a finite set $P$ of atom labels, each with a type in $\mathcal{A}$ and a spelling (a character string). Neither assignment need be injective. The grammar has nonterminals

$$
V = \{\mathbf{S}, \mathbf{X}_1, \mathbf{X}_2, \dots, \mathbf{X}_{\ell_{\max}}\} ,
$$

terminal alphabet $\Sigma$ consisting of all characters, start symbol $\mathbf{S}$, and the convention $\mathbf{X}_0 = \varepsilon$. A SELFIES atom symbol $[\beta\alpha]$ pairs a [bond part](bond-part.md) $\beta \in \{\varepsilon, =, \#, /, \backslash\}$ with a label $\alpha \in P$ of type $\mathrm{type}(\alpha)$. In terminal words and spelling comparisons, $\alpha$ stands for its spelling. Write

$$
d(\beta) = \begin{cases} 1, & \beta \in \{\varepsilon, /, \backslash\} \\ 2, & \beta = \texttt{=} \\ 3, & \beta = \texttt{\#} \end{cases}
\qquad
\tilde{\alpha} = \begin{cases} \alpha, & \alpha \in \mathcal{O} \\ [\alpha], & \text{otherwise,} \end{cases}
$$

with $\mathcal{O} = \{\mathrm{B}, \mathrm{C}, \mathrm{N}, \mathrm{O}, \mathrm{S}, \mathrm{P}, \mathrm{F}, \mathrm{Cl}, \mathrm{Br}, \mathrm{I}\}$ the SMILES organic subset, and let $\beta_{\downarrow}(n)$ denote $\beta$ demoted to order $1 \le n \le d(\beta)$: $\beta$ itself when $n = d(\beta)$, $\varepsilon$ when $n = 1 \neq d(\beta)$, and $\texttt{=}$ when $n = 2 \neq d(\beta)$. With $\ell = \nu(\mathrm{type}(\alpha))$ and $d_0 = \min(\ell, i, d(\beta))$, the symbol $[\beta\alpha]$ selects

$$
\mathbf{S} \to \tilde{\alpha}\,\mathbf{X}_{\ell} ,
\qquad
\mathbf{X}_i \to \begin{cases} \beta_{\downarrow}(d_0)\,\tilde{\alpha}\,\mathbf{X}_{\ell - d_0}, & \ell > 0 \\ \varepsilon, & \ell = 0 \end{cases}
\qquad (1 \le i \le \ell_{\max}) .
$$

The rule set consists of exactly these [selected productions](selected-rule.md) for all pairs of a nonterminal and an atom symbol. Equal productions count only once. If $P$ is empty there are no productions. At the start symbol an atom of valence zero is still emitted, as $\mathbf{S} \to \tilde{\alpha}\mathbf{X}_0 = \tilde{\alpha}$; at $\mathbf{X}_i$ with $i \ge 1$ a symbol whose type has $\nu = 0$ emits nothing and ends the derivation.

## Queue-driven derivation

Starting at $\mathbf{S}$, a [queue step](queue-step.md) pops the head symbol and applies the production it selects at the unique nonterminal. Derivation [stops](stopped.md) when the queue empties or no nonterminal remains. The [output](output-language.md) is read by [deleting nonterminals](erase.md), even if the queue ran out with a continuation still present. This differs from requiring a fully terminal derivation in the [context-free language](../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) of the grammar. The [single-nonterminal and uniqueness statement](selfies-chain-grammar-wanted.md) says that reachable forms contain at most one nonterminal and each finite queue leads from $\mathbf{S}$ to a unique stopped configuration for a nonempty atom-type universe. Each production replaces one nonterminal by at most one, and each step consumes one symbol of the queue.

The index $i$ of $\mathbf{X}_i$ is the bond budget of the *active attachment site*, which is the last emitted atom only while no branch is open. The branch and ring symbols of this chapter are not productions of this grammar: they consume arguments, recurse, and restore the parent state, and a queued ring closure can later consume budget at an atom already derived. The later library grammar stated here and the supplementary grammar of the 2020 paper are different production systems for the same idea.

## Context

Undergraduate to graduate. The chain layer of the SELFIES grammar in the library's streamlined form; the robustness statement of this chapter is about the full decoder, of which this layer is one part.

## Sources

- Alston Lo, Robert Pollice, AkshatKumar Nigam, Andrew D. White, Mario Krenn and Alán Aspuru-Guzik, *Recent advances in the Self-Referencing Embedded Strings (SELFIES) library*, Digital Discovery 2 (2023) 897–908, Section 3.2, Eq. (8) for the grammar $(V, \Sigma, R, S)$ with $V = \{S, X_1, \dots, X_{\max \nu}\}$, and Section 3.3, Eq. (9) for the organic-subset rendering $\tilde{\alpha}$, Eqs. (10)–(11) for the two productions with $d_0 = \min(\ell, i, d(\beta))$ and $X_0 = \varepsilon$, Eq. (12) for the bond order $d(\beta)$ and Eq. (13) for the demotion $\beta_{\downarrow}(n)$. DOI [10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c), PMC10408573.
- Mario Krenn, Florian Häse, AkshatKumar Nigam, Pascal Friederich and Alán Aspuru-Guzik, *Self-referencing embedded strings (SELFIES): A 100% robust molecular string representation*, Machine Learning: Science and Technology 1 (2020) 045024, Figure 2, whose rule table is an earlier and different production system. DOI [10.1088/2632-2153/aba947](https://doi.org/10.1088/2632-2153/aba947), arXiv:[1905.13741v2](https://arxiv.org/abs/1905.13741v2).
