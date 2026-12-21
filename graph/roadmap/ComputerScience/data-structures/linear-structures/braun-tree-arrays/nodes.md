# Nodes

`nodes ls xs rs`: the list of trees obtained by zipping `ls`,
`xs`, `rs` (book §11.5.3), padding a missing left or right child
with `Leaf` (`head?.getD Leaf`): `nodes [] [x] []` has length one.
Its length is `xs.length`.
