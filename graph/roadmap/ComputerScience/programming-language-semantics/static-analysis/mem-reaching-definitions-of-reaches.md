# Reaching definitions analysis is a may analysis

If a definition `d` reaches the point
after a node `v`, that is, some path from `d` to `v` contains no other definition of the variable
that `d` defines, then `d` belongs to the result of the analysis at `v`. The computed sets may be
too large, but they contain every definition that reaches the point along some path. This holds
for every definition, whether or not the entry reaches it. (Møller and Schwartzbach, *Static
Program Analysis*, Section 5.8; Myers, *Reaching definitions and SSA*.)
