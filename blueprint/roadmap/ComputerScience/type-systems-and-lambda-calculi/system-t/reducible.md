# Reducible terms of System T

Reducibility is defined by recursion on types, for terms in
a fixed context $\Gamma$: a term of type $\mathsf{nat}$ is reducible if it is strongly normalizing
under full reduction, and a term $f$ of type $A \Rightarrow B$ is reducible if for every
reducible term $u$ of type $A$ in $\Gamma$ the application $f\,u$ is reducible.
