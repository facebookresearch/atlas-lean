# Costed link-cut operation on handles

For weights in a monoid, charge the call overhead and operate on the handle table. Make-tree
appends a singleton. Access exposes the target; a path query exposes it and reads its cache.
Find-root exposes, walks left, then splays the vertex it returns. Link exposes both endpoints
and attaches the second on the left of the first with the new edge weight at the first. Cut
exposes its target, detaches its left subtree and resets the target's weight to the identity.
The pointer machine does not search the represented forest to validate its calls.
