# Sort Slice Primitive Safety

The complete public contract of the `sortslice` primitives.  It bundles erasure for every movement primitive,
source-order facts under a global explicit-values-mode invariant, in-bounds
execution under exact cell/range premises, cursor validity (including only the
documented one-past endpoint), mode preservation, and common-extent
preservation on every successful array-mutating result.
