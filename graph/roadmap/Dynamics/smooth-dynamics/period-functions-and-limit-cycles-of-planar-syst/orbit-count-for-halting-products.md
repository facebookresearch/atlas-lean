# Orbit-count recurrence for the radial product family

Let $(a_i)_{i\ge 1}$ be a sequence of nonnegative real numbers. For each positive integer $j$, set $s_j=\sum_{i=1}^{j}i a_i$. For each positive integer $k$, define

$$
F_k(x,y)=\prod_{j=1}^{k}(x^2+y^2-s_j),\qquad q_k(x,y)=\bigl(-y+xF_k(x,y),\;x+yF_k(x,y)\bigr).
$$

Let $N_k$ count the distinct periodic orbits of $(x',y')=q_k(x,y)$ on the whole plane, where a periodic orbit is the image of a nonconstant solution defined for all real times and repeating after some positive time. Set $N_0=0$. Each count is finite, and for every positive integer $k$,

$$
N_k-N_{k-1}=\begin{cases}1,&a_k>0,\\0,&a_k=0.\end{cases}
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- D. S. Graça and N. Zhong, "Computing the exact number of periodic orbits for planar flows", Transactions of the American Mathematical Society 375 (2022), 5491–5538, doi:10.1090/tran/8644; arXiv:2101.07701v2, Section 4, proof of Theorem C, p. 11.
