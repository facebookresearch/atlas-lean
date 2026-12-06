# Local Node

The local node of a position relative to the supplied `active` list: `end` where the
position is not in `active`; where it is in `active`, the action of `r` at its head, or
`none` for a principal self-interaction or a silent node. For
`active = graph.activeNodes r`, positions outside `active` are dormant for `r`.
