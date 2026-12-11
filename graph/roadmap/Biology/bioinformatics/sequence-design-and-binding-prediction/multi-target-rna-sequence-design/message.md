# Message of a node to its parent (Algorithm 1)

The message `m_{x → parent x}` at an
assignment `S` sums, over the admissible values `a` of the position `x` introduced at `x`, the
product of the functions assigned to `x` and of the messages of the children of `x`, all evaluated
at `S` with `x` set to `a`. Under the locality hypotheses of `message_dependsOn`, it depends only
on the values of `S` at `sep x`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 1 and Additional file 1, Section H, Eq. (2).
