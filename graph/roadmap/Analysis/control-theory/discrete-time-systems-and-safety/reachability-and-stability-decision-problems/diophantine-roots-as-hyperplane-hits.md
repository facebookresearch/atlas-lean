# Distinct positive Diophantine coordinates correspond to hyperplane hitting times

Let $n\ge 1$ be an integer and $F\in\mathbb Z[y_1,\ldots,y_n]$. For $y=(y_1,\ldots,y_n)\in\mathbb R^n$, put $f_y(X)=\prod_{j=1}^n(X-y_j)$. Let $S\subseteq\mathbb R^{2n+1}$ consist of the real row vectors $(x_0,\ldots,x_n,y_1,\ldots,y_n)$ satisfying $F(y)=0$ and $x_i=f_y(i)$ for every $0\le i\le n$. Set $q_j=(-1)^{j+1}\binom{n+1}{j}$ for $1\le j\le n+1$. Define the $(n+1)\times(n+1)$ integer matrix $C_n$ by $(C_n)_{i+1,i}=1$ for $1\le i\le n$, $(C_n)_{i,n+1}=q_{n+2-i}$ for $1\le i\le n+1$, and zero in all other positions. Let $M$ be the block diagonal matrix with blocks $C_n$ and the $n\times n$ zero matrix, and let $H\subseteq\mathbb R^{2n+1}$ be the hyperplane on which the first coordinate is zero. Then $F$ has a zero with pairwise distinct positive integer coordinates if and only if there exist $p\in S$ and pairwise distinct positive integers $r_1,\ldots,r_n$ such that $pM^{r_i}\in H$ for every $1\le i\le n$.

## Depends on

None.

## Proof depends on

- [A companion matrix advances the sample vector of a polynomial](polynomial-sample-companion-matrix.md)

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, "Multiple Reachability in Linear Dynamical Systems", 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS), IEEE (2025), pp. 651–663, doi:10.1109/LICS65433.2025.00055; arXiv:2403.06515v2, Section III, Lemma III.5 and equation (8), with initial samples indexed from zero.
