# If a closed natural-result function evaluates on the two canonical loops, it returns the same numeral on every pair

**If a closed natural-result function evaluates on the two canonical loops, it returns the
same numeral on every pair.** For every closed PCF term $M$ of type
$A \to B \to \mathsf{nat}$, either $M$ applied to the specific closed terms
$\mathsf{fix}\,(\lambda x.\, x)$ at types $A$ and $B$ has no evaluation, or there is a natural
number $n$ such that $M\,P_1\,P_2$ evaluates to the numeral $n$ for all closed terms $P_1$ of
type $A$ and $P_2$ of type $B$.
