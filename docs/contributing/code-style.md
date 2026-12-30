# Code style

This page says which library a Lean file belongs in, how to write it and which copyright
header it starts with.

## Library roles

Each added or changed module belongs in the library whose role fits its public
model or theorem, not that of the application that motivated a generic result.
Production libraries never import a test library, and no other library imports
`WantedExt`. Keep imports narrow in the three reusable libraries.

| Library | Contains | May import (only these project libraries) |
| --- | --- | --- |
| `MathlibExt` | Reusable, completed mathematics | None |
| `CSLibExt` | Reusable, completed computer-science developments | `MathlibExt` |
| `PhyslibExt` | Reusable, completed physics developments that extend Physlib | `MathlibExt`, `CSLibExt` |
| `Domains` | Proved models specific to an application domain | `MathlibExt`, `CSLibExt`, `PhyslibExt` |
| `WantedExt` | Target statements: established results awaiting Lean proofs, and open problems | `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains` |
| `MathlibExtTest`, `CSLibExtTest`, `PhyslibExtTest`, `DomainsTest` | Tests and diagnostics (and, in `MathlibExtTest`, benchmarks) for the public API of the library each mirrors | That library and what it may import |

`WantedExt` follows [its README](../../library/WantedExt/README.md), and
`PhyslibExt` Physlib's conventions ([Coding style](#coding-style)).
When your proof replaces a `WantedExt` target,
[retire the target](formalising.md#statement-and-proof-tasks), even if the names differ.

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
(`lemma` otherwise). Citations follow [Sources and credits](sources.md).

## Copyright headers

Outside `autoform/`, every Lean file that is original, or mostly original, starts with the
Meta header:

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

CI checks tracked Lean files outside `autoform/` via
`scripts/check_copyright.py --all`; `scripts/check_copyright.py --fix FILE...`
prepends the Meta header. Lean files under `autoform/` are engine
fixtures/templates and carry no header (`scripts/check_copyright.py`).

## Keep the repository clean

Edit Markdown only when needed. Never commit agent memories, notes, plans,
reports, logs or other working files (unneeded agent docs are removed).
Diagrams use their page's names and hold no timings or limits.
