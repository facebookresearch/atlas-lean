# Get Min

Inspect the root of a tree: `getMin .leaf = none` and
`getMin (.node l a r) = some a`. The root is a minimum only when the
input satisfies `heap`; for example, a tree with root `9` and a left
child labelled `1` returns `some 9`. (T. Nipkow (ed.), *Functional
Data Structures and Algorithms*, 2025, §14.1, with the empty case
made explicit by `Option`.)
