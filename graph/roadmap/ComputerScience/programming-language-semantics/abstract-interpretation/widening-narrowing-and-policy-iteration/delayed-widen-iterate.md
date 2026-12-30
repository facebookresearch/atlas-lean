# Iteration with a delay before widening

Let $L$ be a partial order with bottom $\bot$, let $F : L \to L$ and $\nabla : L \times L \to L$ be maps, and let $k$ be a natural number. The sequence starts at $u_0=\bot$. At index $n$, set $u_{n+1}=u_n$ if $F(u_n)\le u_n$. Otherwise set $u_{n+1}=F(u_n)$ when $n<k$, and $u_{n+1}=u_n\nabla F(u_n)$ when $n\ge k$.

## Sources

- P. Cousot and R. Cousot, "Comparing the Galois connection and widening/narrowing approaches to abstract interpretation", *PLILP 1992*, LNCS 631, Springer, 1992, pp. 269–295, Section 4, <https://doi.org/10.1007/3-540-55844-6_142>
- B. Blanchet, P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and X. Rival, "A static analyzer for large safety-critical software", *PLDI 2003*, pp. 196–207, Section 7.1.2, <https://doi.org/10.1145/781131.781153>
