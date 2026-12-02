# Legal weighted link-cut operation

For a monoid of weights, compute legality, updates and answers from the abstract state, not the
pointer heap. Make-tree returns the old count as its handle and increments it. Find-root
returns the represented root; a path query multiplies the stored weights from root to target in
that order, skipping the root and returning the identity on an empty edge path. Thus topology
and preferences alone do not determine the answers. Access and these queries expose the path in
the reference preferences. Link takes a root and a vertex in another tree, exposes both and
makes the new weighted edge preferred. Cut takes a non-root, exposes it and removes its
incoming edge, resetting its weight to the identity.
