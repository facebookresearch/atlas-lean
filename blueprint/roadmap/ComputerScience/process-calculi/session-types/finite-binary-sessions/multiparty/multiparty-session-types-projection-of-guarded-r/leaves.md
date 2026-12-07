# Leaves

The leaves of the silent part below a node, relative to the supplied `active` list:
the first reached nodes that are not supplied-active silent nodes. For
`active = graph.activeNodes r`, these are the first dormant or `r`-involving nodes; a node
that is not supplied-active and silent is its own leaf.
