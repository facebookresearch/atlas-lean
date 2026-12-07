# The weighted number of tardy jobs decision problem

WEIGHTED NUMBER OF TARDY JOBS is the
decision problem that accepts a bitstring $x$ exactly when $x$ decodes, under the canonical
bitstring encoding of weighted tardy jobs instances, to a feasible instance, that is, an instance
having an ordering of its jobs whose weighted number of tardy jobs is at most its bound. A
bitstring that decodes to no instance is rejected. The decoder also accepts noncanonical representations. For example, both `[false, false]` and the canonical `[false, false, true]` decode to the empty job list with bound 2. Both are accepted because its weighted number of tardy jobs is zero.
