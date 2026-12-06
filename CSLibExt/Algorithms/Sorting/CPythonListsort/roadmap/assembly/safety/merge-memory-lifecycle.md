---
declaration: theorem
origin: bridged
statement: formalized
proof: formalized
lean: CPythonListsort.listSortImpl_mergeMemory_lifecycle
---

# Trace-backed temporary-memory lifecycle witness

For an arbitrary Boolean comparator, reverse flag, storage mode, and raw
`SortSlice` satisfying only the platform size bound and the explicit
values-mode invariant, prove that the real `listSortImplTraced?` evaluator
returns a result whose own `trace.memoryEvents` satisfies the exact
`MergeMemoryLifecycle` predicate.

The unique projection theorem is
`listSortImpl_mergeMemory_lifecycle` at
`Assembly/MergeMemorySafety.lean:34`. Its conclusion includes
both the actual result equation and the lifecycle over the concrete
`initialMergeState` and returned-state snapshots. It is projected from
`listSortImplTraced_safe`; this node therefore does not duplicate or replace
the termination evaluator.

The upstream support predicate `AccessTrace.MergeMemoryLifecycle`, defined at
`Assembly/MergeMemoryLifecycle.lean:1060`, has the exact
source-order equation:

1. one `MergeMemoryEvent.initial` snapshot taken from the concrete
   `initialMergeState`;
2. zero or more real directional `MergeMemoryEvent.mergeCall` observations in
   call order, connected by `MergeMemoryCallChain`; and
3. one terminal `MergeMemoryEvent.cleanup` containing the concrete states
   immediately before and after the exit-path `merge_freemem`.

The semantic validity, bounds, and continuity vocabulary consumed by this
definition lives in the earlier
[merge-memory event validity support node](merge-memory-event-validity.md).
The lifecycle quantifies over the same call list appearing in the literal
trace equation and requires every call to be both `Valid` and `Bounded`, the
initializer to satisfy `ActiveCore`, and the final transition to satisfy
`CleanupValid`; no separately supplied history can omit a call or bridge a
state gap.

The chronology is theorem-pinned at each actual instrumentation boundary. An
admitted top-level execution has the concrete initializer as its head by
`listSortImplTraced_initial_event_head`
(`Assembly/ListSortTrace.lean:501`). Each admitted `merge_at`
emits either no lifecycle event or exactly one directional-call event, and its
observed boundaries form one continuous segment; those are the public fields
at `Assembly/MergeAtSafety.lean:1687` and `Assembly/MergeAtSafety.lean:1692`. Final cleanup
is appended from the actual pre-`mergeFreemem` state; the inactive and active
exact-event equations are at
`Assembly/ListSortTrace.lean:186` and `Assembly/ListSortTrace.lean:200`.

The helper-segment and terminal-tail composition theorems are at
`Assembly/MergeMemoryLifecycle.lean:1027` and `Assembly/MergeMemoryLifecycle.lean:1041`; the
initializer assembly theorem is at
`Assembly/MergeMemoryLifecycle.lean:1080`. Adding the memory
channel does not alter existing results. For prepending, result, erasure,
ordinary accesses, push depths, fuel, and stack depth are pinned at
`Assembly/AccessTrace.lean:542`, `Assembly/AccessTrace.lean:554`,
`Assembly/AccessTrace.lean:604`, `Assembly/AccessTrace.lean:617`,
`Assembly/AccessTrace.lean:697`, and `Assembly/AccessTrace.lean:750`; the
corresponding append pins are at `Assembly/AccessTrace.lean:548`,
`Assembly/AccessTrace.lean:560`, `Assembly/AccessTrace.lean:610`,
`Assembly/AccessTrace.lean:624`, `Assembly/AccessTrace.lean:704`, and
`Assembly/AccessTrace.lean:758`. The success-conditional insertion used by
directional calls has the same six pins at `Assembly/AccessTrace.lean:566`,
`Assembly/AccessTrace.lean:573`, `Assembly/AccessTrace.lean:712`,
`Assembly/AccessTrace.lean:720`, `Assembly/AccessTrace.lean:728`, and
`Assembly/AccessTrace.lean:766`.

## Depends on

- [Merge-memory event validity and continuous-segment support](merge-memory-event-validity.md)
- [`list_sort_impl`](../../transcription/list-sort-impl.md)
- [Array-access, push-depth, and merge-memory trace model](access-trace.md)

## Proof depends on

- [`list_sort_impl` fuel adequacy and actual traced evaluator](termination.md)

## Sources

- [Verbatim `merge_init`](../../../sources/listobject-excerpts.md#merge-init)
- [Verbatim `merge_freemem`](../../../sources/listobject-excerpts.md#merge-freemem)
- [Verbatim `merge_getmem`](../../../sources/listobject-excerpts.md#merge-getmem)
- [Verbatim `merge_at`](../../../sources/listobject-excerpts.md#merge-at)
- [Verbatim `list_sort_impl`](../../../sources/listobject-excerpts.md#list-sort-impl)
- [Modeling boundary](../../../sources/toplevel-theorems.md#explicit-scope-boundary)
