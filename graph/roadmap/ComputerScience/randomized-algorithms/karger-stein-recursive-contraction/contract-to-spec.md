# Contract To spec

Let the input multigraph be valid and the target no larger than its vertex count. In every
outcome in the support of `contractTo`, the output state is valid and has at least the target
number of vertices. It either has exactly that many vertices or has no edges. If the input has an
edge and the target is strictly smaller than its vertex count, the output has fewer vertices than
the input. The accompanying vertex map lifts every output cut to an input cut of the same weight.
