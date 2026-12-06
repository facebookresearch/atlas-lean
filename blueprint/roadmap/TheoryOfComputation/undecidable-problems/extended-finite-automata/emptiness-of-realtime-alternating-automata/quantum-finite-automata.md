# Quantum finite automata

A quantum finite automaton is a realtime automaton with a finite-dimensional quantum register that applies a superoperator for each input symbol and measures acceptance after the input; a nondeterministic one accepts the words of positive acceptance probability, a universal one those of acceptance probability $1$.

Let $\Sigma$ be a finite input alphabet with end-markers $\vdash,\dashv$ and $\tilde\Sigma=\Sigma\cup\{\vdash,\dashv\}$. A (realtime) *quantum finite automaton* (QFA) is a tuple $M=(Q,\Sigma,\{\mathcal E_\sigma:\sigma\in\tilde\Sigma\},|v_0\rangle,P)$ where $Q=\{q_1,\dots,q_n\}$, each $\mathcal E_\sigma=\{E_{\sigma,1},\dots,E_{\sigma,l_\sigma}\}$ is a superoperator given by $n\times n$ operation elements with $\sum_k E_{\sigma,k}^\dagger E_{\sigma,k}=I$, $|v_0\rangle$ is a basis state and $P=\{P_a,P_r\}$ is a projective measurement applied after $\dashv$. On $\vdash w\dashv=\sigma_1\cdots\sigma_m$ the density matrix evolves as $\rho_j=\sum_k E_{\sigma_j,k}\,\rho_{j-1}E_{\sigma_j,k}^\dagger$ from $\rho_0=|v_0\rangle\langle v_0|$, and the acceptance probability is $f_M(w)=\operatorname{Tr}(P_a\rho_m)$. A *nondeterministic* QFA (NQFA) accepts $L=\{w: f_M(w)>0\}$; a *universal* QFA (UQFA) accepts $L=\{w: f_M(w)=1\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Section 4, the definitions of QFAs, NQFAs and UQFAs.
