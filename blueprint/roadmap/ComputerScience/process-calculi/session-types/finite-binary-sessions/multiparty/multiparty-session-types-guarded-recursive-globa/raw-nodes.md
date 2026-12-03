# Raw Nodes

Nodes of the positions of a type in pre-order, starting at position `start`; `binders`
lists the positions of the enclosing binders, innermost first. A binder is an alias of its
body; a variable is an alias of its binder (a free variable aliases itself).
