# Denotation of a System T term

The denotation of a term $t$ of type $A$ in context
$\Gamma$, in an environment $\eta$ for $\Gamma$, is the element of the denotation of $A$ defined
by recursion on $t$: a variable $x$ denotes $\eta(x)$; an abstraction $\lambda b$ denotes the
function sending $a$ to the denotation of $b$ in $\eta$ extended by $a$; an application $f\,a$
denotes the denotation of $f$ applied to the denotation of $a$; $\mathsf{zero}$ denotes $0$;
$\mathsf{succ}\,t$ denotes the successor of the denotation of $t$; and $\mathsf{R}\,u\,v\,t$
denotes $g(m)$, where $m$ is the denotation of $t$ and $g$ is defined by primitive recursion by
$g(0) = [\![u]\!]$ and $g(k + 1) = [\![v]\!]\,(g(k))\,(k)$.
