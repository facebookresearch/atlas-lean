# Program

A program for interprocedural analysis: a designated main procedure; for each node, the
procedure it belongs to; for each procedure `p`, a start node and an exit node, both belonging to
`p`; an ordinary (intraprocedural) flow relation on nodes that relates only nodes of the same
procedure; and, for each call index `i : Call`, a call node (distinct indices have distinct call
nodes), a return-site node belonging to the procedure of that call node, and a called procedure.
