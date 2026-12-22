# Delete

Delete a key by splaying (Nipkow's `delete`, FDSA §21.1): splay `x`
to the root; if the splayed root is `x`, replace it by the rightmost key
of the left subtree, splayed to the root of that subtree, with the right
subtree attached (the rightmost key is the maximum of the left subtree
when the tree is a search tree). If the splayed root is not `x` the
splayed tree is returned unchanged.
