# If a closed natural-result function evaluates on the canonical loop, it returns the same numeral on every argument

**If a closed natural-result function evaluates on the canonical loop, it returns the same
numeral on every argument.** For every closed PCF term $M$ of type $A \to \mathsf{nat}$, either
$M$ applied to the specific closed term $\mathsf{fix}\,(\lambda x.\, x)$ of type $A$ has no
evaluation, or there is a natural number $n$ such that $M\,P$ evaluates to the numeral $n$ for
every closed term $P$ of type $A$.
