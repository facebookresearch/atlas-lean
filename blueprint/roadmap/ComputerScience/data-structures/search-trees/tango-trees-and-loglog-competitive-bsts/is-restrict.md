# Restriction of a binary tree to a key set (specification)

`IsRestrict keys tree result`
holds when `result` keeps each node of `tree` whose key is contained in the red-black tree
`keys`, with every subtree whose root key is not replaced by `.nil`. This is a `Prop`
specification of restriction; any computable function realizing it lives in the proved
library.
