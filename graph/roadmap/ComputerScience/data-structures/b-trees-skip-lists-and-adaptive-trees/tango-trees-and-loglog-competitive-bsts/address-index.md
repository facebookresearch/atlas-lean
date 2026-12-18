# Address Index

The path code of the node at a root-to-node address (`false` = left, `true` = right): the root
has code 1, and an address whose first step is left (right), followed by an address `a`, has code
`2c` (`2c + 1`), where `c` is the code of `a`.
