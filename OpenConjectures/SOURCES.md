# Imported code: sources and notices

This library copies 599 Lean files from `formal-math`, snapshot
`d68020c2f7426dcf6cff29bffc63cd1ed5c50415`, at the same repository-relative
`OpenConjectures/` paths. The source project is not changed.

ATLAS adds Meta copyright/license headers, restores upstream notices omitted
by earlier ports, and removes the `Atlas.` adapter prefix from sixteen imports
whose providers already exist here. Seven source-author comments use a generic
"automated assistance" label; human credit is retained where present. Non-license
source prose is omitted from 425 OEIS modules and 70 other modules, as recorded
per file in the manifest. An OEIS quotation is also omitted from
`BailliePSWConjecture`. Two helper documentation directives receive new
descriptions instead. Code, author credits, source citations, and original
notices remain. No imported mathematical declaration or proof is changed. The
new integration and tests use ATLAS's root license; the original code retains
the third-party notices below.

[The per-file manifest](../provenance/open-conjectures.json) records source and
imported SHA-256 hashes, immutable public upstream URLs and hashes, original
licenses, import adaptations, and the source's adequacy/status labels. A label
such as `needs_review` remains exactly that: compilation is not a new review of
the statement's mathematical faithfulness or its current open status.

## Upstream code

- 220 files have Apache-2.0 upstream code from
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).
  Original 2025/2026 Formal Conjectures Authors notices are restored in the
  corresponding files; the original [Apache license](LICENSES/formal-conjectures.txt)
  is retained verbatim.
- 374 files additionally pass through
  [LeanOpenProblems](https://github.com/epoch-research/LeanOpenProblems).
  Its [complete original license](LICENSES/LeanOpenProblems.txt) retains the
  MIT notice, `Copyright (c) 2026 Epoch AI`, and its separate Apache-2.0
  third-party notice for Formal Conjectures code, including the stated
  modification, "Filtered to certain problem subsets". Each applicable file
  retains both sets of attribution.
- The Erdős Problem 450 helper additionally retains the MIT notice from
  [williamjblair/lean-proofs](https://github.com/williamjblair/lean-proofs),
  `Copyright (c) 2026 Will Blair`, alongside its Formal Conjectures notice.
  The [complete original license](LICENSES/williamjblair-lean-proofs.txt)
  is retained, including its third-party-file notice.
- The OeisA159829 result traces to
  [KitaKen1/oeis-a159829-conjecture1-counterexample](https://github.com/KitaKen1/oeis-a159829-conjecture1-counterexample).
  Its [original Apache-2.0 license](LICENSES/oeis-a159829-counterexample.txt)
  is retained verbatim. The source names no copyright holder; none is invented.
- Four files already carry explicit Apache-2.0 notices in the source snapshot.
  Those original notices remain unchanged, as detailed below. The license text
  is also provided in [LICENSE.Apache-2.0](LICENSE.Apache-2.0).

This is a selected import, not a repository-wide license declaration for the
source project. Of 534 candidate upstream ports, 520 are included and 14 remain
withheld because source provenance or dependency provenance is unresolved.
Two additional helper files supply the Vaught and Bateman–Horn ports' required
definitions. Beyond that candidate inventory, 67 statement modules, four
result modules, the standalone Erdős Problem 450 helper, and the Leinster group
helper were traced by
whole-declaration and proof comparison, not a partial line-overlap threshold.
The result modules retain known lemmas, proofs of particular variants, and
counterexamples; they do not supply proofs of the remaining open claims.
Declaration mappings and comment-only source-prose omissions are recorded
where they resolved an earlier provenance or source-text flag. Files without
demonstrated source terms, raw problem prompts, archives, reviews, and execution
records are not copied.
The license of a paper, dataset, or dependency is not treated as the license of
an entry's Lean code. Public source citations remain where available.

## Constant-round LCL tree decidability

File: `ComputerScience/ConstantRoundLCLTreeDecidability/Statement.lean`.

Original notice: `Copyright (c) 2026 The formal-math Contributors.`;
`SPDX-License-Identifier: Apache-2.0`.

Mathematical sources retained from the upstream entry:

- Sebastian Brandt, “An introduction to the LOCAL model,” in *Mini-Workshop:
  Descriptive Combinatorics, LOCAL Algorithms and Random Processes*,
  Oberwolfach Report 8/2022, pp. 435–438, Open Problem 2,
  [DOI 10.4171/OWR/2022/8](https://doi.org/10.4171/OWR/2022/8).
- Christoph Grunau, Václav Rozhoň, and Sebastian Brandt, *The Landscape of
  Distributed Complexities on Trees and Beyond*,
  [arXiv:2202.04724v2](https://arxiv.org/abs/2202.04724v2), Question 1.7.
- Václav Rozhoň, *Invitation to Local Algorithms*,
  [arXiv:2406.19430v2](https://arxiv.org/abs/2406.19430v2), Problem 2.34.
- Alkida Balliu, Sebastian Brandt, Yi-Jun Chang, Dennis Olivetti, Mikaël Rabie,
  and Jukka Suomela, *The distributed complexity of locally checkable problems
  on paths is decidable*, PODC 2019,
  [arXiv:1811.01672](https://arxiv.org/abs/1811.01672), for the path case.

These are references to the mathematical question, not copied source text.
The upstream entry records partial progress as of October 22, 2026. This import
makes no newer literature-status claim.

## Generalized star-height decidability

File: `ComputerScience/GeneralizedStarHeightDecidability/Statement.lean`.

Original notice: `Copyright (c) 2026 The formal-math Contributors.`;
`SPDX-License-Identifier: Apache-2.0`.

Mathematical sources retained from the original file:

- Janusz A. Brzozowski, “Open problems about regular languages,” in *Formal
  Language Theory: Perspectives and Open Problems*, Academic Press, 1980,
  pp. 23–47.
- Jean-Éric Pin, Howard Straubing, and Denis Thérien, “Some results on the
  generalized star-height problem,” *Information and Computation* 101 (1992),
  pp. 219–250, [DOI 10.1016/0890-5401(92)90063-L](https://doi.org/10.1016/0890-5401(92)90063-L).
- Jacques Sakarovitch, *Elements of Automata Theory*, Cambridge University
  Press, 2009, p. 171.
- Jean-Éric Pin, *Open problems about regular languages, 35 years later*,
  2017, [HAL hal-01614375](https://hal.science/hal-01614375).
- Théo Pierron, [*Induction Schemes: From Language Separation to Graph
  Colorings*](https://perso.liris.cnrs.fr/tpierron/phd.pdf), doctoral thesis,
  Université de Bordeaux, 2019, §3.1.

The upstream file's most recent verified discussion is from 2019; its current
open status is explicitly recorded as unknown. The import does not remove
that qualification.

## Book Ramsey numbers

Files: `GraphTheory/BookRamseyNumbers/Statement.lean` and
`GraphTheory/BookRamseyNumbers/Helper/BinaryEncoding.lean`.

Original notice in both files:

> Copyright (c) 2026 Codex Rowan. All rights reserved.
> Released under Apache 2.0 license as described in the file LICENSE.
> Authors: Codex Rowan

Mathematical source: Epoch AI Open Problems, “Book Ramsey Numbers,”
`ramsey-book-graphs`, from the
[open-problems data archive](https://epoch.ai/data/open_problems_data.zip).
Only the Apache-2.0 Lean code is imported, not the source prompt or archive.

The formalization uses positive natural inputs, records Boolean adjacency
bits in column-major order, and preserves leading zeros through exact ASCII
encoding. It does not model Python execution, an example script, or a
one-minute runtime requirement. The upstream entry makes no current
literature-status claim and provides no graph construction.
