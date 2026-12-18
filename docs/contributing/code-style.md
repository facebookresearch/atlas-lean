# Code style

## Coding style

Lean code follows the
[Mathlib style guide](https://leanprover-community.github.io/contribute/style.html),
which the linters set in `lakefile.toml` enforce. Use the weakest typeclasses
that suffice (`Semiring` before `Ring`, `Finite` before `Fintype` when nothing
is enumerated), and name namespaces after the mathematics, never after a
chapter, a task id or a theorem number. `PhyslibExt` also follows
Physlib's conventions: files are organized by physics, every definition has a
docstring, module documentation uses Physlib's numbered headings, and
`theorem` is reserved for results well known in the physics literature
(`lemma` otherwise).

## Citing papers and books

Add one BibTeX entry per cited edition, each in its own file named after its
key, `docs/references/<key>.bib`, so that pull requests adding different
sources never edit the same lines. The entries already in
[`docs/references.bib`](../references.bib) stay there, and a key appears only
once across both, ignoring letter case. Give each entry a stable key starting
with an ASCII letter and containing only ASCII letters, digits, hyphens or
underscores, and a public `url` on its own line. Use a versioned URL when
numbering or pagination depends on the version. Reuse the key for different
locations in the same edition.

In a declaration docstring, keep the exact section, theorem, equation or page
in the label, in parentheses. Start a separate `Source:` paragraph so that the
wiki generator can move it into the page's **Sources** section:

```markdown
Source: [L. Tóth, *Proofs, generalizations and analogs of Menon's identity: a survey*
(§1.1, (1.2), p. 3)][toth2021menon].
```

Use the same `[Author, *Title* (Location)][key]` notation in a module docstring's
`## References` section. The location is optional for a whole-work citation.
The wiki generator resolves keys from the bibliography in `Source:` paragraphs
to clickable links. It leaves other Markdown reference-style links as written.
In Markdown outside this pipeline (for example, a GitHub PR description), use
an ordinary link unless the document defines the Markdown reference itself.

## Copyright headers

Every Lean file outside `autoform/` starts with the Meta header:

```lean
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
```

Code from another project keeps that project's notice:

- A file mostly copied from another project starts with that project's
  copyright and license header instead, such as the Apache 2.0 header of
  Formal Conjectures or that of the Mathlib file it copies.
- A mostly original file that adapts code keeps the Meta header and adds a
  second block naming, for the adapted portions only, each source file, its
  copyright holder, license and authors:

```lean
/-
Portions of this file are adapted from:

`Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean` (Mathlib):
Copyright (c) 2018 Chris Hughes. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne
-/
```

A credit to a record of a dataset that `NOTICE` lists may leave out the
dataset's authors, and its holder where the dataset names one, since `NOTICE`
names them; it keeps the record, the dataset, its version and license, and any
original source it names.

CI checks every tracked Lean file outside `autoform/` with
`scripts/check_copyright.py --all`; `scripts/check_copyright.py --fix FILE...`
adds the Meta header. The Lean files under `autoform/` are AutoformBot's probe
templates and test fixtures, whose bytes its tools read back, so they carry no
header.

## Keep the repository clean

Add or change Markdown only when the task needs it. Never commit memories,
notes, plans, reports, logs or other agent working files. Documentation an
agent wrote that nobody needs is removed.

A diagram uses the names of the page it illustrates and holds no timing or
limit, which would go stale.
