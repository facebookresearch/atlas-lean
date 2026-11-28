# Bottom-up handle splay

For weights in a monoid, splay a handle bottom up. Within an auxiliary tree, a zig-zig rotates
the parent first and a zig-zag rotates the target first; a last unpaired edge takes one
rotation. Each rotation repairs the two ordered caches and costs one unit; completion costs one
more. The loop returns no heap if its fuel runs out.
