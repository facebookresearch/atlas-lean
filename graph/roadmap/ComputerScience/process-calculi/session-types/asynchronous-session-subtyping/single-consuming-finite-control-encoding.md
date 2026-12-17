# Finite-control encoding for a single-consuming queue machine

Let $M$ be a single-consuming queue machine with state set $Q$, queue alphabet $\Gamma$, initial state $s$, and transition function $\delta$. Choose distinct recursion variables $v_q$ for $q\in Q$ and another variable $t$ distinct from all of them. Use $\Gamma$ as the session label set. Define the fallback type

$$
P=\mu t.\,\mathbin{\&}\{a:\oplus\{b:t\}_{b\in\Gamma}\}_{a\in\Gamma}.
$$

For $S\subseteq Q$ and $q\in Q$, let $F_S(q)=v_q$ if $q\in S$. Otherwise, writing $\delta(q,a)=(r_a,w_a)$ for each $a\in\Gamma$, set

$$
F_S(q)=\mu v_q.\,\mathbin{\&}\{a:W_{S\cup\{q\}}(w_a,r_a)\}_{a\in\Gamma}.
$$

For $S\subseteq Q$, $r\in Q$, and $w\in\Gamma^*$, the auxiliary term $W_S(w,r)$ is defined by $W_S(\varepsilon,r)=F_S(r)$. For $w=bu$ with $b\in\Gamma$ and $u\in\Gamma^*$, let $W_S(bu,r)=\oplus\{a:L_a\}_{a\in\Gamma}$, where $L_b=W_S(u,r)$ and $L_a=P$ for $a\ne b$. The finite-control encoding of $M$ is the closed type $F_{\varnothing}(s)$.

## Depends on

- [Single-consuming queue machine](single-consuming-queue-machine.md)
- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "On the boundary between decidability and undecidability of asynchronous session subtyping", Theoretical Computer Science 722, 19–51 (2018), doi:10.1016/j.tcs.2018.02.010, arXiv:1703.00659v3, Section 4.3, Definition 4.9 and Figure 4(a).
