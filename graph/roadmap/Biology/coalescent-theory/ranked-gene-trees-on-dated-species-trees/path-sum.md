# Path Sum

For a prescribed ranked history and terminal payoff $K$, let $A(E,q)$ sum
weights over allocations of the remaining mergers to the finite epochs in $E$. It satisfies
$A([],q)=K(q)$ and, for first epoch $(P,t)$ and remaining list $E'$, the recursion

$$A((P,t)::E',q)=\sum_{0\le m\lt n-q} I_P(q,m,t) A(E',q+m).$$

Here $I_P$ is the ordered interval integral; the sum is empty when $n\le q$.
