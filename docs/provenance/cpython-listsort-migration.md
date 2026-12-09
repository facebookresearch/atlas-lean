# Migration of `Atlas/CPythonListsort`

Part of [#5408](https://github.com/facebookresearch/atlas-lean/issues/5408); see also the
[remaining-Atlas record](remaining-atlas.md).

The CPython listsort development formalizes the list sort of a pinned CPython snapshot: its
comparator-independent safety, keyed and unkeyed functional correctness, temporary-memory
lifecycle safety and the PowerSort merge-cost bound. Its Lean modules were ported from Lean and
Mathlib `v4.33.1` to the root toolchain (Lean and Mathlib `v4.36.0`) and moved into `CSLibExt`, under
`CSLibExt/Algorithms/Lean/Sort/CPythonListsort/`. The namespace `CPythonListsort` and every
declaration name are kept; the twelve regressions that used `native_decide` moved to a test file,
where the kernel checks them (below).

## Archive

The development is no longer in the repository tree. Its last version is archived at revision
[`257af1d307d1ca9a6b5fe7c96b20d70592305014`](https://github.com/facebookresearch/atlas-lean/tree/257af1d307d1ca9a6b5fe7c96b20d70592305014/Atlas/CPythonListsort),
the merge of tree 34 into `main`, its last change. Every source path in this record is a path
under `Atlas/CPythonListsort/` at that revision. Besides its 117 `Code` modules, the directory held:

- `Code.lean`, the root import file: not ported, since Lake builds every module of `CSLibExt`;
- `README.md`, with the public results, the claim boundary (summarized below) and the
  transcription-review provenance;
- `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` of the standalone Lake package;
- `roadmap/` (106 files), the development's own blueprint, exported from development commit
  [`7a5f47de2501d41980fafa0a363c61c2a2fa688c`](https://github.com/neelsomani/cpython-listsort-lean/commit/7a5f47de2501d41980fafa0a363c61c2a2fa688c)
  of [`neelsomani/cpython-listsort-lean`](https://github.com/neelsomani/cpython-listsort-lean), with
  its source citations and the human-reviewed transcription targets;
- `sources/` (8 files): the verified CPython C excerpts and design notes, the upstream pins, the
  Munro-Wild PowerSort paper and source map, the project-authored theorem contract and the Mathlib
  prior-art map;
- `verify/` (3 files): `VERIFY.md`, `verify_excerpts.py`, which compares `sources/` with the pinned
  CPython commit, and `verify_trust_boundary.py`, which enforced the `native_decide` allowlist that
  the port removes.

These stay in the archive. The root graph gets pages for the new modules from their docstrings in
the graph-sync batch, not from the archived roadmap.

## Pinned implementation source

CPython commit
[`67e6be72be9c0b75a31795ed42f9afb5eb431d47`](https://github.com/python/cpython/commit/67e6be72be9c0b75a31795ed42f9afb5eb431d47),
with SHA-256 digests `ae082e295971b1c7cd2156d43421be07c6f4faf5fdf3577c695de22dcc564432` for
`Objects/listobject.c` and `674d514b968e2a9b6f785ca2cbd99e09edc63bbc0f3698033391c27f53757512` for
`Objects/listsort.txt`.

## Public results

| Result | Declaration | Module |
| --- | --- | --- |
| Comparator-independent safety | `CPythonListsort.listsort_safe` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortSafety` |
| Keyed functional correctness | `CPythonListsort.listsort_correct_keyed` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ListSortCorrectness` |
| Unkeyed functional correctness | `CPythonListsort.listsort_correct` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ListSortCorrectness` |
| Temporary-memory lifecycle safety | `CPythonListsort.listSort_mergeMemory_safe` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemorySafety` |
| PowerSort merge-cost bound | `CPythonListsort.listsort_mergeCost_bound` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortCostBound` |

## Claim boundary

From the archived `README.md`. Comparator model v1 uses a pure total Boolean comparator and an
immutable snapshot of already-computed keys paired with payloads. Functional correctness assumes a
strict weak order; safety, storage-lifecycle safety and merge-cost accounting do not. Key-function
evaluation, exception-raising or stateful comparisons, mutation during sorting, allocation failure,
interpreter reentrancy, compiler correctness and runtime behaviour below C are outside scope. The
theorems concern the Lean model; its correspondence to the pinned C is supported by
machine-verified source excerpts and human-reviewed transcription, not by a machine-checked
C-refinement proof. The model keeps the sorted list and the merge scratch storage in two separate
stores, so the non-overlap of a short keyed sort's keys array with the inline scratch storage in
C's `ms.temparray` is not proved. The selected platform fixes `int` at 32 bits, so exact
balanced-cycle minrun equivalence is limited to `mr_e < 32`; the public results use the
unconditional bound `1 ≤ minrun ≤ 64` (`minrunNextN_output_bounds`). The cost theorem uses the
lengths of the runs actually pushed, and bounds the logical merge cost, not the paper's comparison
count.

## Modules

Each `Code/<path>.lean` became `CSLibExt/Algorithms/Lean/Sort/CPythonListsort/<path>.lean`, except
`Assembly/PowerSortCostRegression.lean`, whose only theorem and its fixtures moved to the test file.

| Source file | Module |
| --- | --- |
| `Code/Assembly/AccessTrace.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.AccessTrace` |
| `Code/Assembly/AlphabeticCostBound.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.AlphabeticCostBound` |
| `Code/Assembly/BinarysortSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.BinarysortSafety` |
| `Code/Assembly/CountRunSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.CountRunSafety` |
| `Code/Assembly/FoundNewRunSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.FoundNewRunSafety` |
| `Code/Assembly/GallopCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.GallopCorrectness` |
| `Code/Assembly/GallopLeftSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.GallopLeftSafety` |
| `Code/Assembly/GallopRightSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.GallopRightSafety` |
| `Code/Assembly/GallopSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.GallopSafety` |
| `Code/Assembly/ListSortCollapseCost.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortCollapseCost` |
| `Code/Assembly/ListSortCostBound.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortCostBound` |
| `Code/Assembly/ListSortInputMode.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortInputMode` |
| `Code/Assembly/ListSortLocalBounds.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortLocalBounds` |
| `Code/Assembly/ListSortMergePolicy.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortMergePolicy` |
| `Code/Assembly/ListSortPolicyBridge.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortPolicyBridge` |
| `Code/Assembly/ListSortPolicyEndpoints.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortPolicyEndpoints` |
| `Code/Assembly/ListSortSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortSafety` |
| `Code/Assembly/ListSortScanPolicy.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortScanPolicy` |
| `Code/Assembly/ListSortScanReached.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortScanReached` |
| `Code/Assembly/ListSortSupport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortSupport` |
| `Code/Assembly/ListSortTermination.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortTermination` |
| `Code/Assembly/ListSortTrace.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ListSortTrace` |
| `Code/Assembly/MergeAtSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeAtSafety` |
| `Code/Assembly/MergeCost.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeCost` |
| `Code/Assembly/MergeForceCollapseSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeForceCollapseSafety` |
| `Code/Assembly/MergeGetmemRequestBound.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeGetmemRequestBound` |
| `Code/Assembly/MergeGetmemStorageValid.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeGetmemStorageValid` |
| `Code/Assembly/MergeHiSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeHiSafety` |
| `Code/Assembly/MergeLoSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeLoSafety` |
| `Code/Assembly/MergeMemcpyProvenance.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemcpyProvenance` |
| `Code/Assembly/MergeMemoryLifecycle.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemoryLifecycle` |
| `Code/Assembly/MergeMemorySafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeMemorySafety` |
| `Code/Assembly/MergePolicyReplay.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergePolicyReplay` |
| `Code/Assembly/MergeTracePrimitives.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeTracePrimitives` |
| `Code/Assembly/MergeTreeCost.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.MergeTreeCost` |
| `Code/Assembly/Order.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.Order` |
| `Code/Assembly/PowerEntropyBound.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.PowerEntropyBound` |
| `Code/Assembly/PowerSortCostRegression.lean` | `CSLibExtTest.Algorithms.Lean.Sort.CPythonListsort.KernelRegressionsTests` (its one theorem and its fixtures) |
| `Code/Assembly/PowerSortPolicyCost.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.PowerSortPolicyCost` |
| `Code/Assembly/PowerTreeEntropy.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.PowerTreeEntropy` |
| `Code/Assembly/ReverseSliceSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ReverseSliceSafety` |
| `Code/Assembly/ScanPowerForestInvariant.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.ScanPowerForestInvariant` |
| `Code/Assembly/SortSliceSafety.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.SortSliceSafety` |
| `Code/Assembly/TempStorageLiveness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.TempStorageLiveness` |
| `Code/Assembly/TopLevelErasure.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.TopLevelErasure` |
| `Code/Assembly/TopLevelErasureForceCollapse.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.TopLevelErasureForceCollapse` |
| `Code/Assembly/TopLevelErasureFound.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.TopLevelErasureFound` |
| `Code/Assembly/TopLevelErasureHi.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Assembly.TopLevelErasureHi` |
| `Code/Correctness/BinarysortCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.BinarysortCorrectness` |
| `Code/Correctness/CountRunCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.CountRunCorrectness` |
| `Code/Correctness/DescendingRunInvariant.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.DescendingRunInvariant` |
| `Code/Correctness/DescendingRunNormalization.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.DescendingRunNormalization` |
| `Code/Correctness/EntrySnapshotPermutation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.EntrySnapshotPermutation` |
| `Code/Correctness/FoundNewRunCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.FoundNewRunCorrectness` |
| `Code/Correctness/ListSortCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ListSortCorrectness` |
| `Code/Correctness/MergeAtCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeAtCorrectness` |
| `Code/Correctness/MergeAtCorrectnessSupport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeAtCorrectnessSupport` |
| `Code/Correctness/MergeForceCollapseCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeForceCollapseCorrectness` |
| `Code/Correctness/MergeHiCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeHiCorrectness` |
| `Code/Correctness/MergeHiInvariant.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeHiInvariant` |
| `Code/Correctness/MergeLoCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeLoCorrectness` |
| `Code/Correctness/MergeLoInvariant.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeLoInvariant` |
| `Code/Correctness/MergeLoRegressionKernel.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeLoRegressionKernel` |
| `Code/Correctness/MergeMovementCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeMovementCorrectness` |
| `Code/Correctness/MergeSemanticPre.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeSemanticPre` |
| `Code/Correctness/MergeTargetConsistency.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.MergeTargetConsistency` |
| `Code/Correctness/OccurrenceErasure.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OccurrenceErasure` |
| `Code/Correctness/OccurrenceErasureMerges.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OccurrenceErasureMerges` |
| `Code/Correctness/OccurrenceErasureScan.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OccurrenceErasureScan` |
| `Code/Correctness/OriginRelabelEquivariance.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OriginRelabelEquivariance` |
| `Code/Correctness/OriginRelabelMerges.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OriginRelabelMerges` |
| `Code/Correctness/OriginRelabelScan.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.OriginRelabelScan` |
| `Code/Correctness/PendingRunCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.PendingRunCorrectness` |
| `Code/Correctness/ReverseModeAlgebra.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ReverseModeAlgebra` |
| `Code/Correctness/ReverseModeCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ReverseModeCorrectness` |
| `Code/Correctness/ReverseRangeSupport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ReverseRangeSupport` |
| `Code/Correctness/ReverseScanTransport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ReverseScanTransport` |
| `Code/Correctness/ReverseSliceCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ReverseSliceCorrectness` |
| `Code/Correctness/ScanCorrectnessSupport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanCorrectnessSupport` |
| `Code/Correctness/ScanLoopCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanLoopCorrectness` |
| `Code/Correctness/ScanRemainder.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanRemainder` |
| `Code/Correctness/ScanStepCorrectness.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepCorrectness` |
| `Code/Correctness/ScanStepSupport.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.ScanStepSupport` |
| `Code/Correctness/SortSliceRange.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.SortSliceRange` |
| `Code/Correctness/StableMerge.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Correctness.StableMerge` |
| `Code/Equivalence/Minrun.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.Minrun` |
| `Code/Equivalence/MinrunResults.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.MinrunResults` |
| `Code/Equivalence/Powerloop.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.Powerloop` |
| `Code/Equivalence/PowerloopResults.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Equivalence.PowerloopResults` |
| `Code/Policy/BoundaryPowerGeometry.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.BoundaryPowerGeometry` |
| `Code/Policy/FoundNewRunPreservation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.FoundNewRunPreservation` |
| `Code/Policy/MergeAtPreservation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.MergeAtPreservation` |
| `Code/Policy/MergeForceCollapsePreservation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.MergeForceCollapsePreservation` |
| `Code/Policy/MergeTopPowerPreservation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.MergeTopPowerPreservation` |
| `Code/Policy/PendingLayout.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.PendingLayout` |
| `Code/Policy/PushRunPreservation.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.PushRunPreservation` |
| `Code/Policy/StackDepth.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.StackDepth` |
| `Code/Policy/StackPowers.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Policy.StackPowers` |
| `Code/Transcription/Binarysort.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Binarysort` |
| `Code/Transcription/Comparator.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Comparator` |
| `Code/Transcription/CountRun.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.CountRun` |
| `Code/Transcription/FoundNewRun.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.FoundNewRun` |
| `Code/Transcription/Gallop.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Gallop` |
| `Code/Transcription/ListSortImpl.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.ListSortImpl` |
| `Code/Transcription/MergeAt.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeAt` |
| `Code/Transcription/MergeForceCollapse.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeForceCollapse` |
| `Code/Transcription/MergeHi.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeHi` |
| `Code/Transcription/MergeInitStorage.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeInitStorage` |
| `Code/Transcription/MergeLo.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeLo` |
| `Code/Transcription/MergeMemory.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeMemory` |
| `Code/Transcription/MergeState.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.MergeState` |
| `Code/Transcription/Minrun.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Minrun` |
| `Code/Transcription/Powerloop.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Powerloop` |
| `Code/Transcription/ReverseSlice.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.ReverseSlice` |
| `Code/Transcription/SortSlice.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.SortSlice` |
| `Code/Transcription/TempStorageInvariant.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.TempStorageInvariant` |
| `Code/Transcription/Word.lean` | `CSLibExt.Algorithms.Lean.Sort.CPythonListsort.Transcription.Word` |

## Port changes

- **Module system.** Each file is a `module` with `public import`s and an
  `@[expose] public section`; `Assembly/MergeMemcpyProvenance.lean` imports `Lean.Elab.Command`
  as `public meta import` for its compile-time audit of the evaluator bodies.
- **Private declarations named in public ones.** Where a public declaration names a private one,
  both carry `set_option backward.privateInPublic true in` (with `.warn false` on the public one),
  as `CSLibExt/Encoding/ExpGolomb.lean` does: 116 private and 112 public declarations. Four
  theorems that only private regressions used became private, since the module system resolves
  their names through the private declaration they are about: `MovementTempLive.pure`, `.map`
  and `.bind` (`Assembly/MergeTracePrimitives.lean`) and `listSort_small_boundary_regression`
  (`Correctness/ListSortCorrectness.lean`).
- **Implicit arguments.** The root build sets `autoImplicit = false`; the 834 declarations that
  relied on auto-bound implicits (`κ`, `ν`, `α`, `n`, ...) name them in an untyped implicit binder
  right after the declaration name, in the order auto-binding gave, and
  `Transcription/MergeMemory.lean` declares `universe u v`.
- **Lean and Mathlib changes.** `Assembly/AlphabeticCostBound.lean` unfolds `Real.binEntropy`
  through `Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub`, as the definition is no longer
  exposed; in `Correctness/ScanRemainder.lean`, `norm_num` now closes two goals the old proof
  finished by hand, and the three lines after each are removed.
- **Kernel-checked regressions.** The root libraries reject `native_decide`, and their audit allows
  only `propext`, `Classical.choice` and `Quot.sound`. The twelve regressions the development
  proved by `native_decide`, which no Lean declaration consumes, moved with copies of the private
  fixtures they name to `CSLibExtTest/Algorithms/Lean/Sort/CPythonListsort/KernelRegressionsTests.lean`,
  where `decide +kernel` proves each. That file is not a module, so the kernel can unfold core
  definitions, such as `Array.eraseIdx`, that module files do not expose. The twelve are
  `mergeAt_slide_regression`, `mergeAt_thirdLast_slide_regression`,
  `foundNewRunLoop_taken_merge_regression`,
  `mergeForceCollapse_threeRun_equalKey_payload_regression`,
  `listSortScan_long_run_no_extension_regression`,
  `listSortScan_policy_merge_then_push_regression`,
  `listSort_forward_keyed_duplicate_exact_regression`,
  `listSort_reverse_keyed_duplicate_exact_regression`,
  `listSort_mergeMemory_lo_event_regression`, `listSort_mergeMemory_hi_event_regression`,
  `listSort_mergeMemory_released_growth_regression` and
  `listSort_powerSort_cost_rotation_regression`. Fixtures that only they used left the source
  modules, and five lines that turned off the `native_decide` linter before plain `decide`
  examples are gone.
- **Documentation.** Docstrings and module notes no longer refer to the archived roadmap or to the
  verification scripts.

All 3,700 named declarations of the `Code` modules (2,680 of them theorems) keep their names; the
five private fixtures copied into the test file also remain in their source modules.
