# A bottom-denoting filler at an active variable prevents a ground term from evaluating

Let $t$ be a PCF
term of the ground type of natural numbers in typing context $\Gamma$, and let $x$ be a
variable of type $B$ that is active in $t$. For every substitution $\sigma$ of closed terms for
the variables of $\Gamma$ such that $x\sigma$ denotes $\bot$, the closed term $t\sigma$ has no
evaluation.
