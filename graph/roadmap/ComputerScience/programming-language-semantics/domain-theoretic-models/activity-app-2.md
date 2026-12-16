# The strictness consequence of the activity lemma for two arguments

Let $M$ be a closed
PCF term of type $A \to B \to \mathsf{nat}$, and $N_1$ and $N_2$ closed terms of types $A$ and
$B$ such that $M\,N_1\,N_2$ evaluates to the numeral $n$. Then one of three things holds for all
closed terms $P_1$ of type $A$ and $P_2$ of type $B$: $M\,P_1\,P_2$ evaluates to $n$; or
$M\,P_1\,P_2$ has no evaluation whenever $P_1$ denotes $\bot$; or $M\,P_1\,P_2$ has no evaluation
whenever $P_2$ denotes $\bot$.
