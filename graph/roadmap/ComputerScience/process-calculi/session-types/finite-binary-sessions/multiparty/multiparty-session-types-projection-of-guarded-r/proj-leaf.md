# Proj Leaf

One layer of projection onto `r`, with continuations related by `R`. The dormant rule
anchors a dormant continuation to `end` without checking below it, and the other leaf rules
project the actions of `r`; the silent rules are inductive, so the silent part is finite. At
a non-dormant silent choice, `silentChoice` checks every branch entry against the same local
type `T` (plain merging). There is no rule for a principal self-interaction.
