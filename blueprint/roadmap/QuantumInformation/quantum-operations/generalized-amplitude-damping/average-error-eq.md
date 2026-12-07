# Average Error eq

For a length-$n$ code with $M>0$ equiprobable messages, let $\rho_a$ be the density matrix
encoding message $a\in\operatorname{Fin}(M)$ and let $(D_a)_a$ be the collective decoding POVM:
$D_a\succeq 0$ and $\sum_a D_a=I$. With $\Phi_n$ the $n$-use generalized amplitude-damping
channel at parameters $\gamma,\nu\in[0,1]$, the average decoding error is

$$
1-\frac{1}{M}\sum_{a\in\operatorname{Fin}(M)}
  \operatorname{Re}\operatorname{Tr}(D_a\,\Phi_n(\rho_a)).
$$

Here $\operatorname{Re}\operatorname{Tr}$ is the real part of the matrix trace; each summand
is the Born probability of decoding $a$ when $a$ was sent.
