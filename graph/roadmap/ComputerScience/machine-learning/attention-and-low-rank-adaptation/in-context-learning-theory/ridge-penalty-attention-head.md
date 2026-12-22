# One ReLU attention head supplies the ridge-penalty update

Let $d,N\ge1$ be integers, $\eta>0$, and $\lambda\ge0$. Take $N$ labeled pairs $(x_i,y_i)\in\mathbb R^d\times\mathbb R$ and a query $x_{N+1}\in\mathbb R^d$. For $1\le i\le N+1$, let $h_i=[x_i;y_i';w;1;t_i]\in\mathbb R^{2d+3}$, where the same $w\in\mathbb R^d$ appears in every column, $y_i'=y_i$ and $t_i=1$ for $i\le N$, and $y_{N+1}'=t_{N+1}=0$. Use one head in the normalized ReLU self-attention layer on these $N+1$ columns. Let its query and key maps both send a vector to its next-to-last coordinate times the first standard basis vector. Let its value map multiply coordinates $d+2$ through $2d+1$ by $-\eta\lambda$ and set all other coordinates to zero. Then the head contributes $[0_{d+1};-\eta\lambda w;0_2]$ to every column before the residual addition, where $0_r$ is the zero vector in $\mathbb R^r$. The parameter block thus receives exactly the gradient-step contribution for the penalty $w\mapsto(\lambda/2)\|w\|_2^2$, with $\|\cdot\|_2$ the Euclidean norm.

## Depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Normalized ReLU self-attention](normalized-relu-attention.md)

## Proof depends on

None.

## Sources

- Y. Bai, F. Chen, H. Wang, C. Xiong, and S. Mei, "Transformers as Statisticians: Provable In-Context Learning with In-Context Algorithm Selection", Advances in Neural Information Processing Systems 36 (2023), arXiv:2306.04637v2, Appendix C.5, proof of Corollary C.1, p. 41.
