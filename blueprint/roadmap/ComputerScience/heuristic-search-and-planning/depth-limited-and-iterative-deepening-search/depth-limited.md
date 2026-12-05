# Depth Limited

Run depth-limited DFS from `s`, allowing at most `limit` actions. Test `s` even when
`limit = 0`, and, below the cutoff, visit each child's subtree before generating the next
child. Return the first solution and the number of generated nodes, including `s`.
