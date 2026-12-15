# Using Atlas-Lean

## Depend on Atlas-Lean from your Lean project

A Lean project that uses Atlas-Lean needs three files. The first,
`lean-toolchain`, names the same Lean version as Atlas-Lean:

```text
leanprover/lean4:v4.36.0
```

The second, `lakefile.toml`, requires the `atlas` package and declares your
own library:

```toml
name = "atlas_example"
defaultTargets = ["AtlasExample"]

[[require]]
name = "atlas"
git = "https://github.com/facebookresearch/atlas-lean"
rev = "24c77411d37f17e76626a2f859fddc562bb36fcd"

[[lean_lib]]
name = "AtlasExample"
```

The third is your library's root file, `AtlasExample.lean`; the next section
gives a first one.

Pin a commit of `main` and copy that commit's `lean-toolchain`; when you move
the pin, update both together.

Then fetch the dependencies and build:

```sh
lake update
lake exe cache get
lake build
```

The cache step fetches Mathlib's prebuilt files. The CSLib, Physlib and
Atlas-Lean modules your imports need are compiled from source, so the first
build can take a while.

## Try an example

Bell numbers count how many ways you can partition a finite set into nonempty
groups. The theorem in this example gives that total by adding up the counts
for each possible number of groups: the Bell number $B_n$ is the sum of the
Stirling numbers of the second kind $S(n, k)$ for $k = 0, \ldots, n$. You'll
import the theorem from Atlas-Lean and ask Lean to show its exact statement.
Put these two lines in `AtlasExample.lean`:

```lean
import MathlibExt.Combinatorics.Enumerative.BellStirlingSum

#check MetaMathlibExt.bell_eq_sum_stirlingSecond
```

If `lake build` finishes without errors and `#check` prints the theorem's
statement, your project has imported Atlas-Lean successfully:

```text
MetaMathlibExt.bell_eq_sum_stirlingSecond (n : ℕ) : n.bell = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k
```

You can now use the theorem in your own proofs without having to prove it
again. The proof is in
[`BellStirlingSum.lean`](https://github.com/facebookresearch/atlas-lean/blob/24c77411d37f17e76626a2f859fddc562bb36fcd/MathlibExt/Combinatorics/Enumerative/BellStirlingSum.lean).

## How the repository is organized

Atlas-Lean's Lean code is organized into five libraries:

- [`MathlibExt/`](../MathlibExt/README.md): reusable, fully proved extensions
  to Mathlib.
- [`CSLibExt/`](../CSLibExt/README.md): reusable, fully proved
  computer-science developments built on `MathlibExt`.
- [`PhyslibExt/`](../PhyslibExt/README.md): reusable, fully proved physics
  developments built on Physlib.
- [`Domains/`](../Domains/README.md): proved domain models: biology, economics
  and finance, operations research, materials science, chemistry, transport,
  and urban planning.
- [`WantedExt/`](../WantedExt/README.md): target statements: established
  results awaiting Lean proofs, and open problems.

See the [library table](../README.md#libraries) for the test libraries. The
graph's pages live in [`graph/`](../graph/README.md), and the documentation
in [`docs/`](README.md).

## Building a checkout

To build Atlas-Lean itself from a clone, see
[building a checkout](contributing/picking-work.md#building-a-checkout).
