# Pattern matching with ordered holes

`Matches p tree holes` holds when each covered
operator of the closed tree has the arity of the corresponding pattern node and satisfies
its predicate. `holes` lists the subtrees at hole occurrences from left to right. A hole
contributes its subtree once; an operator concatenates its operands' contributions in
increasing operand index. A pattern with no holes contributes the empty list.
