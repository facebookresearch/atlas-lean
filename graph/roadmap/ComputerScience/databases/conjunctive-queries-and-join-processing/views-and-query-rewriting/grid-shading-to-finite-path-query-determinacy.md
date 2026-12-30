# Reduction from grid shading to finite path-query determinacy

For the grid-shading problem, let $\mathcal A$ be the instances that properly shade some finite square and $\mathcal B$ the instances that properly shade neither any finite square nor the infinite quarter-plane grid. A finite language over an edge alphabet defines a binary path query by matching the endpoint pairs of labeled walks whose words belong to that language. Finite determinacy means that any two finite graphs with equal answers to all views also have equal answers to the target query. Unrestricted determinacy asks for the same implication over all graphs.

**Lemma (Głuch, Marcinkowski and Ostropolski-Nalewaja).** There is a computable map $\mathfrak R$ taking a grid-shading instance $I$ to a finite alphabet $\Sigma$, a finite family $\mathcal Q$ of finite languages over $\Sigma$, and a finite target language $Q_0$ over $\Sigma$. Every word in each constructed language is nonempty. The outputs satisfy both implications:

- If $I\in\mathcal A$, then $\mathcal Q$ does not finitely determine $Q_0$.
- If $I\in\mathcal B$, then $\mathcal Q$ determines $Q_0$ in the unrestricted sense.

The lemma does not prescribe a determinacy answer for an instance outside $\mathcal A\cup\mathcal B$.

## Proof sketch

The construction in Section 6 uses auxiliary letters and grid-edge letters. A grid-edge letter records one of two types, a horizontal or vertical orientation, a warm or cold temperature, and a shade from the input instance. Temperature and shade are separate from the red–green copies used in Escape. The family $\mathcal Q$ consists of three groups: the good languages build the grid, the bad languages detect violations of the shading rules, and the ugly languages rule out unintended constructions, including mismatches between temperature and red–green color. The target $Q_0$ is the union of a starting language $Q_{\mathrm{start}}$ with every bad and ugly language. The alphabet is finite, and the templates use only bounded wildcard lengths and positive-length words, so the languages can be enumerated effectively and satisfy the hypotheses of the Escape lemma.

For $I\in\mathcal B$, Sections 8–14 give Crocodile's strategy. An opening from a bad or ugly language allows Crocodile to request its red counterpart between the distinguished endpoints, which loses for Fugitive. On the remaining openings, the strategy uses the good languages to force the grid construction while Fugitive chooses the shades. The bad and ugly languages let Crocodile punish deviations. Avoiding a losing path would therefore give a proper shading of a finite square or of the quarter plane, contrary to $I\in\mathcal B$. Escape then rules out a counterexample to unrestricted determinacy.

For $I\in\mathcal A$, the verification at the end of Section 14 uses a properly shaded finite square to obtain a finite red–green counterexample: its two color graphs agree on every view, and the green target holds at the distinguished pair without a red target there. It is essential that this direction supplies a finite graph. A winning strategy in the unrestricted Escape lemma alone would not imply finite nondeterminacy.

## Depends on

- [Finite and impossible grid shadings are recursively inseparable](finite-and-impossible-grid-shadings-are-inseparable.md) — the grid-shading rules and the two classes of instances.
- [Determinacy of a query by views](determinacy-of-a-query-by-views.md)
- [Language denoted by a regular expression](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regex-denoted.md)

## Proof depends on

- [Escape characterizes path-query nondeterminacy](escape-characterizes-path-query-nondeterminacy.md)

## Sources

- Grzegorz Głuch, Jerzy Marcinkowski and Piotr Ostropolski-Nalewaja, *The First Order Truth Behind Undecidability of Regular Path Queries Determinacy*, ICDT 2019, <https://doi.org/10.4230/LIPIcs.ICDT.2019.15>. In <https://arxiv.org/html/1808.07767v2>, Lemma 5.3 (two implications), Section 6 (the map), and Sections 7–14 (its verification, with the finite direction at the end of Section 14).
