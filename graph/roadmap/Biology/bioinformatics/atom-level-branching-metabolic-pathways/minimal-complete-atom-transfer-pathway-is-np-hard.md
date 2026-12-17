# Minimal complete atom-transfer pathway is NP-hard

Let $\mathcal{R}$ be a finite set of reactions over a set of metabolites, where each metabolite consists of distinct atom positions and $\mathcal{A}$ is the set of all atom positions. Each reaction $r$ carries an **atom mapping** $\Gamma(r) \subseteq \mathcal{A} \times \mathcal{A}$ sending substrate atoms to product atoms (a reversible reaction is modelled as two reactions). For $P \subseteq \mathcal{R}$, the **atom graph** $G(P)$ has vertex set $\mathcal{A}$ and an edge $a \to a'$ for every $(a, a') \in \Gamma(r)$, $r \in P$. The pathway $P$ **transfers** $s$ to $t$ if $G(P)$ has a directed path $s \to t$; write $f_P(S)$ for the atoms reachable from a set $S$. Assume the target set $T$ is nonempty. For source and target atom sets $S, T \subseteq \mathcal{A}$ define the score

$$Z_O(P, S, T) = \frac{|f_P(S) \cap T|}{|T|},$$

the fraction of target atoms derivable from source atoms; $P$ is **complete** if $Z_O = 1$. Pathways may branch: different target atoms may be reached along different reaction chains.

**Problems.** *Find-Branching-Pathways*: given $\mathcal{R}$, $S$, $T$, an integer $l$ and a threshold $w$, list all $P \subseteq \mathcal{R}$ with $Z_O(P, S, T) \ge w$ and $|P| < l$. *Find-Minimal-Pathway*: find such a $P$ of minimum cardinality.

**Lemma (decision version).** Given a finite atom graph whose reaction mappings are matchings and a natural reaction budget $l$, it is NP-hard to decide whether some set of fewer than $l$ reactions makes every target atom reachable from a source atom. Reachability includes paths of length zero.

## Remarks

The source's claims beyond the statement above. Pitkänen, Jouhten and Rousu state as their Corollary 1 that Find-Branching-Pathways is NP-hard (Computational Problems, after Lemma 1).

## Sources

- E. Pitkänen, P. Jouhten and J. Rousu, "Inferring branching pathways in genome-scale metabolic networks", BMC Systems Biology 3 (2009) 103, Methods (definitions of atom graph and $Z_O$), Computational Problems 1–2, Lemma 1, Corollary 1 and Lemma 2, <https://doi.org/10.1186/1752-0509-3-103>, PMCID PMC2791103.
