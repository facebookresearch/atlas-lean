# Variables in the position evaluation demands first

Let $x$ be a variable of type $B$ in a
typing context $\Gamma$. The variable $x$ is active in a PCF term in context $\Gamma$ when it
occupies the position whose value call-by-name evaluation of the term demands first: $x$ is
active in the term $x$ itself; if $x$ is active in $f$, then it is active in every application
$f\,a$; and if $x$ is active in a term $t$ of the ground type of natural numbers, then it is
active in $\mathsf{succ}\,t$, in $\mathsf{pred}\,t$ and in every zero test
$\mathsf{ifz}\,t\,s_1\,s_2$. No rule looks inside a λ-abstraction or an argument, so a variable
that only a later β-step brings into this position, such as $x$ in $(\lambda y.\, y)\,x$, is
not active.
