# Ensemble Value eq

Let $(w_a,\rho_a)_{a\in I}$ be a finite ensemble of $n$-qubit density matrices, with
$w_a\ge 0$ and $\sum_{a\in I}w_a=1$. For the $n$-use generalized amplitude-damping channel
$\Phi_n$ with parameters $\gamma,\nu\in[0,1]$, set $A_a=\Phi_n(\rho_a)$ and
$\bar A=\sum_{a\in I}w_a A_a$. The ensemble's Holevo information in bits is

$$
\frac{\operatorname{Re}\operatorname{Tr}f(\bar A)
-\sum_{a\in I}w_a\,\operatorname{Re}\operatorname{Tr}f(A_a)}{\log 2},
$$

where $f(t)=-t\log t$ for $t>0$, $f(0)=0$, and $f$ acts on each matrix by spectral
functional calculus. Here $\log$ is natural, $\operatorname{Tr}$ is the matrix trace, and
$\operatorname{Re}$ takes its real part.
