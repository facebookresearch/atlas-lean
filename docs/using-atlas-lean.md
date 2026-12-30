# Using Atlas-Lean

Atlas-Lean is the Lean library of [ATLAS](../README.md). It extends Mathlib, CSLib and
Physlib with more results in mathematics, computer science and physics. Import one, and
you can use it in your own Lean project without proving it again.

## Depend on Atlas-Lean from your Lean project

Your project needs three files. The first, `lean-toolchain`, names the same Lean version
as Atlas-Lean:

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

Pin `rev` to a commit of `main` and copy that commit's `lean-toolchain`; when you move the
pin, update both together.

The third, `AtlasExample.lean`, holds the Lean code you want to build. The next section
gives you a first one, then builds the project.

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

With all three files in place, fetch the dependencies and build:

```sh
lake update
lake exe cache get
lake build
```

The cache step fetches Mathlib's prebuilt files. The CSLib, Physlib and
Atlas-Lean modules your imports need are compiled from source, so the first
build can take a while.

If `lake build` finishes without errors and `#check` prints the theorem's
statement, your project has imported Atlas-Lean successfully:

```text
MetaMathlibExt.bell_eq_sum_stirlingSecond (n : ℕ) : n.bell = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k
```

You can now use the theorem in your own proofs without having to prove it
again. The proof is in
[`BellStirlingSum.lean`](https://github.com/facebookresearch/atlas-lean/blob/24c77411d37f17e76626a2f859fddc562bb36fcd/MathlibExt/Combinatorics/Enumerative/BellStirlingSum.lean).

## The libraries

The README's [library table](../README.md#libraries) lists Atlas-Lean's
libraries. The graph's pages live in [`graph/`](../graph/README.md), and the
documentation in [`docs/`](README.md).

## Building a checkout

To build Atlas-Lean itself from a clone, run these commands from the repository root.
Replace the example module with the one you're working on:

```sh
# Fetch Mathlib and its dependencies, already built
lake exe cache get
# Build one module and what it imports
lake build MathlibExt.QuantumInformation.Finite.InstructionNets
```

ATLAS has no downloadable build: Lake compiles CSLib, Physlib and ATLAS's own
modules from source, as far as the target needs them. A full build
(`lake build`, or `scripts/check.sh`) of a fresh checkout takes hours; later
builds recompile only what changed.
