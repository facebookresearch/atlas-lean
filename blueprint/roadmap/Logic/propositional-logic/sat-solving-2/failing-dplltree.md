# Failing DPLL search subtree

A finite search subtree for `F`, indexed by its root
assignment (with `none` for unset variables) and number of conflict leaves. A conflict leaf
exhibits an input clause with all literals false. A decision on an unset variable has two
children, one at each Boolean value, and adds their leaf counts. Unit propagation assigns
an unset variable to satisfy a literal of an input clause whose other distinct literals are
already false. It keeps the leaf count of its only child.
