# Tait reducibility for closed terms of the extended calculus

Reducibility of a closed
term is defined by recursion on its type. At a base type, the unit type and the boolean type, a
term is reducible when it terminates. At a function type $A \Rightarrow B$, a term $f$ is
reducible when it terminates and $f\,a$ is reducible for every reducible closed term $a$ of type
$A$. At a product type $A \times B$, a term is reducible when it evaluates to a pair
$\langle a, b\rangle$ of values with $a$ and $b$ reducible. At a sum type $A + B$, a term is
reducible when it evaluates to $\mathsf{inl}\,a$ for a reducible value $a$ or to
$\mathsf{inr}\,b$ for a reducible value $b$.
