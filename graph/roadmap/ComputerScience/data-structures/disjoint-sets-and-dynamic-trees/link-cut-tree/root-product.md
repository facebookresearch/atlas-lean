# Locally maintained caches give the inorder product

Let the weights form a monoid. If a nonempty binary tree satisfies the storage relation for a
heap, weight function and root up-pointer, then lookup at its root handle returns an allocated
record whose summary is the product of the weights of the inorder list, in order and with each
occurrence counted. A missing child contributes the identity: the leaf equation uses both
identity laws, and associativity combines the subtree products without reordering them. Neither
commutativity nor balance is required.
