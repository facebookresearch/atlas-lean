# Readback

Read back the local tree of a leaf as a local type: each action node becomes a binder
over its action, a node already on the stack becomes the variable of its binder, and a
dormant leaf becomes `end`. Here `fuel` is the remaining budget: zero returns `end` before
checking stack membership; with positive fuel, a repeated position returns its variable,
and reading a fresh action consumes one unit. The full readback in `project?` maintains
`fuel + stack.length = graph.size + 1`.
