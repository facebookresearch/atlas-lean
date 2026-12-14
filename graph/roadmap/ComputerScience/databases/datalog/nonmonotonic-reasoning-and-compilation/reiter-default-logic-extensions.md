# Reiter: extensions of default theories and existence for normal defaults

Extensions of a default theory are characterized by a stage-wise construction relative to the extension itself; every normal default theory has an extension, normal theories are semi-monotonic, and distinct extensions of a normal theory are mutually inconsistent.

**Theorem (Reiter, 1980).** A *closed default* is $\frac{\alpha : \beta_1, \dots, \beta_n}{\gamma}$ with first-order sentences $\alpha, \beta_i, \gamma$; it is *normal* if $n = 1$ and $\beta_1 = \gamma$. For a closed default theory $(D, W)$, with $D$ and $W$ of arbitrary cardinality, and a set $E$ of sentences, let $\Gamma(E)$ be the smallest set that contains $W$, is closed under first-order consequence, and contains $\gamma$ whenever $\frac{\alpha : \beta_1, \dots, \beta_n}{\gamma} \in D$, $\alpha \in \Gamma(E)$ and $\neg \beta_i \notin E$ for all $i$. An *extension* is a fixpoint $E = \Gamma(E)$.

1. $E$ is an extension of $(D, W)$ if and only if $E = \bigcup_{i \ge 0} E_i$, where $E_0 = W$ and $E_{i+1}$ is the set of first-order consequences of $E_i$ together with all $\gamma$ for defaults in $D$ with $\alpha \in E_i$ and $\neg \beta_j \notin E$ for all $j$.
2. Every closed normal default theory has an extension; if $W$ is inconsistent, its unique extension is the set of all sentences.
3. (Semi-monotonicity.) If $D \subseteq D'$ are sets of closed normal defaults and $E$ is an extension of $(D, W)$, then $(D', W)$ has an extension $E' \supseteq E$.
4. (Orthogonality.) If $E \ne F$ are extensions of a closed normal default theory, then $E \cup F$ is inconsistent.

## Expansion

Item 1 is proved by showing that the union of the stages is closed under the conditions defining $\Gamma(E)$ and is contained in every such set. For item 2, if $W$ is inconsistent, $\Gamma(E)$ is the set of all sentences for every $E$, which is then the unique extension. If $W$ is consistent, well-order $D$ and build a transfinite sequence: $F_0 = \mathrm{Th}(W)$, at a successor step add the consequent of the least default $\frac{\alpha : \gamma}{\gamma}$ not yet used with $\alpha \in F_\lambda$ and $\gamma$ consistent with $F_\lambda$, closing under consequence, and take unions at limits; consistency is preserved at successor steps because $\gamma$ is consistent with $F_\lambda$, and at limits by compactness. The sequence stops, before an ordinal of cardinality above $\lvert D \rvert$, when no default qualifies; the final set $F$ is consistent, and by item 1 it is an extension, since a default with prerequisite in $F$ and justification consistent with $F$ has been applied. Item 3 runs the same construction for $D'$ starting from $E$ instead of $\mathrm{Th}(W)$; every default of $D$ used for $E$ stays applicable, so the result contains $E$ and is an extension of $(D', W)$. For item 4, suppose $E \cup F$ is consistent. Then by induction on the stages of item 1, every stage of $E$ is contained in $F$: if $\alpha \in E_i \subseteq F$ and $\gamma \in E$ is the consequent of a normal default applied in $E$, then $\neg \gamma \notin F$ by consistency of $E \cup F$, so $\gamma \in \Gamma(F) = F$, and $F$ is closed under consequence; hence $E \subseteq F$, symmetrically $F \subseteq E$, and $E = F$. This argument uses deductive closure, so incompatibilities derived only later from background formulas are covered.

Key unstated prerequisites needed before this node is ready for formalization:

- Reiter's operator $\Gamma$ and the stage characterization of extensions.
- Transfinite constructions with compactness for consistency at limit stages.
- Deductive closure and the induction on stages used for orthogonality.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Reiter, "A logic for default reasoning", Artificial Intelligence 13(1–2) (1980), pp. 81–132, [doi:10.1016/0004-3702(80)90014-4](https://doi.org/10.1016/0004-3702%2880%2990014-4) (Theorem 2.1 (stage characterization) and the theorems on normal default theories in Section 3: existence, semi-monotonicity and orthogonality of extensions).
