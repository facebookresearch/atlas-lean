# Applicative approximation of closed PCF terms

For each PCF type $A$, the relation
"$M$ applicatively approximates $N$" between closed terms $M$ and $N$ of type $A$ is defined by
recursion on $A$. At the ground type of natural numbers, $M$ applicatively approximates $N$ when,
for every natural number $n$, if $M$ evaluates to the numeral $n$ then so does $N$. At a
function type $A \to B$, $M$ applicatively approximates $N$ when, for every closed term $P$ of
type $A$, the application $M\,P$ applicatively approximates $N\,P$ at type $B$. Evaluation is
big-step call-by-name evaluation.
