# The strictness consequence of Plotkin's activity lemma for PCF

Let $t$ be a PCF term of
the ground type of natural numbers in typing context $\Gamma$, and let $\sigma$ be a
substitution of closed terms for the variables of $\Gamma$ such that $t\sigma$ evaluates to the
numeral $n$. Then either $t\sigma'$ evaluates to the numeral $n$ for every substitution
$\sigma'$ of closed terms for the variables of $\Gamma$, or there is a variable $x$ of $\Gamma$
such that $t\sigma'$ has no evaluation for every such $\sigma'$ for which $x\sigma'$ denotes
$\bot$. The variable $x$ need not be active in $t$. This is a consequence of Plotkin's Lemma 4.2,
whose second alternative also gives a residual context and uniform reductions to it; those are
not part of this statement.
