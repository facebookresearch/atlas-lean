# A companion matrix advances the sample vector of a polynomial

For an integer $d\ge 1$, set $q_j=(-1)^{j+1}\binom{d+1}{j}$ for $1\le j\le d+1$. Define the $(d+1)\times(d+1)$ integer matrix $C_d$ by $(C_d)_{i+1,i}=1$ for $1\le i\le d$, $(C_d)_{i,d+1}=q_{d+2-i}$ for $1\le i\le d+1$, and zero in all other positions. Let $e_1$ be the first standard column vector of length $d+1$. For every real polynomial $f$ of degree $d$ and every integer $t\ge 0$, with $C_d^0$ the identity matrix,

$$
(f(0),f(1),\ldots,f(d))C_d^t e_1=f(t).
$$

## Depends on

None.

## Proof depends on

- [Integer samples of a polynomial satisfy a binomial recurrence](polynomial-sampling-recurrence.md)

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, "Multiple Reachability in Linear Dynamical Systems", 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS), IEEE (2025), pp. 651–663, doi:10.1109/LICS65433.2025.00055; arXiv:2403.06515v2, Section III, companion-matrix construction and equation (7) after Lemma III.4, with initial samples indexed from zero.
